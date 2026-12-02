/* ====================================================================
 *  MarkRun - Analyse lexicale par AFD construits en C
 *  Chaine : expression reguliere -> AFN (Thompson) -> AFD (construction
 *           des sous-ensembles) -> AFD minimal (Moore) -> scanner
 *           (plus long prefixe, priorite au premier lexeme de la table).
 *
 *  Compilation : gcc -O2 -Wall -o markrun_afd markrun_afd.c
 *  Usage       : ./markrun_afd fichier.mr [-d]     (-d : affiche l'AFD)
 * ==================================================================== */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <ctype.h>
#include <errno.h>
#include <stdarg.h>

#define NSYM     128          /* alphabet : ASCII 0..127                 */
#define MAX_NFA  16384
#define MAX_DFA  4096
#define MAX_ID_LEN     31
#define MAX_INT_VALUE  2147483647L
#define MAX_REAL_VALUE 1.0e12
#define MAX_STRING_LEN 255

/* ------------------------------------------------------------------ */
/*  1. Specification lexicale : les expressions regulieres du langage  */
/*     L'ordre = priorite (mots-cles avant ID).                        */
/* ------------------------------------------------------------------ */
enum { K_NORMAL, K_WS, K_NL, K_COMMENT, K_HEADING };

typedef struct { const char *name; const char *re; int kind; } TokDef;

static const TokDef defs[] = {
  /* mots-cles */
  {"INT_TYPE","int",K_NORMAL},   {"REAL_TYPE","real",K_NORMAL},
  {"BOOL_TYPE","bool",K_NORMAL}, {"STRING_TYPE","string",K_NORMAL},
  {"CONST","const",K_NORMAL},    {"TRUE","true",K_NORMAL},
  {"FALSE","false",K_NORMAL},    {"AND","and",K_NORMAL},
  {"OR","or",K_NORMAL},          {"NOT","not",K_NORMAL},
  {"DIV_INT","div",K_NORMAL},    {"READ","read",K_NORMAL},
  /* titres Markdown (doivent commencer la ligne) */
  {"PROGRAM",    "#[ \\t]+program",     K_HEADING},
  {"VARIABLES",  "##[ \\t]+variables",  K_HEADING},
  {"BEGIN",      "##[ \\t]+begin",      K_HEADING},
  {"ENDPROGRAM", "##[ \\t]+endprogram", K_HEADING},
  {"IF",         "##[ \\t]+if",         K_HEADING},
  {"ELSE",       "##[ \\t]+else",       K_HEADING},
  {"ENDIF",      "##[ \\t]+endif",      K_HEADING},
  {"WHILE",      "##[ \\t]+while",      K_HEADING},
  {"ENDWHILE",   "##[ \\t]+endwhile",   K_HEADING},
  {"REPEAT",     "##[ \\t]+repeat",     K_HEADING},
  {"ENDREPEAT",  "##[ \\t]+endrepeat",  K_HEADING},
  /* table de declarations */
  {"HEADER", "\\|[ \\t]*nom[ \\t]*\\|[ \\t]*type[ \\t]*\\|[ \\t]*valeur[ \\t]*\\|", K_NORMAL},
  {"RULE",   "\\|[ \\t]*-+[ \\t]*\\|[ \\t]*-+[ \\t]*\\|[ \\t]*-+[ \\t]*\\|",       K_NORMAL},
  /* identificateurs et litteraux */
  {"ID",     "[A-Za-z_][A-Za-z0-9_]*", K_NORMAL},
  {"REAL",   "[0-9]+\\.[0-9]+([eE][+-]?[0-9]+)?|[0-9]+[eE][+-]?[0-9]+", K_NORMAL},
  {"INT",    "[0-9]+", K_NORMAL},
  {"STRING", "\"([^\"\\\\\\r\\n]|\\\\[\"\\\\nt])*\"", K_NORMAL},
  /* operateurs et ponctuation */
  {"EQ","==",K_NORMAL}, {"NE","!=",K_NORMAL}, {"LE","<=",K_NORMAL},
  {"GE",">=",K_NORMAL}, {"ASSIGN","=",K_NORMAL}, {"LT","<",K_NORMAL},
  {"GT",">",K_NORMAL},  {"PLUS","\\+",K_NORMAL}, {"MINUS","-",K_NORMAL},
  {"MULT","\\*",K_NORMAL}, {"DIV","/",K_NORMAL}, {"MOD","%",K_NORMAL},
  {"PIPE","\\|",K_NORMAL}, {"COMMA",",",K_NORMAL}, {"SEMICOLON",";",K_NORMAL},
  {"LPAREN","\\(",K_NORMAL}, {"RPAREN","\\)",K_NORMAL},
  {"LBRACKET","\\[",K_NORMAL}, {"RBRACKET","\\]",K_NORMAL},
  /* a ignorer */
  {"COMMENT","<!--([^-]|-+[^->]|->)*-+->", K_COMMENT},
  {"WS",     "[ \\t]+",          K_WS},
  {"NEWLINE","\\r?\\n|\\r",      K_NL},
};
#define NTOK ((int)(sizeof defs / sizeof defs[0]))

/* ------------------------------------------------------------------ */
/*  2. Expression reguliere -> AFN (construction de Thompson)          */
/*     Syntaxe : a  .  [abc] [a-z] [^...]  \c  (r)  r*  r+  r?  rs  r|s */
/* ------------------------------------------------------------------ */
typedef struct {
    uint64_t cs[2];           /* ensemble de caracteres de la transition */
    int has_cs, cs_to;
    int eps[2], neps;         /* transitions epsilon                      */
    int tok;                  /* >=0 : etat final du lexeme tok           */
} NState;

static NState nfa[MAX_NFA];
static int nfa_n = 0, nfa_start;

static void die(const char *m) { fprintf(stderr, "erreur: %s\n", m); exit(1); }

static int new_state(void)
{
    if (nfa_n >= MAX_NFA) die("AFN trop grand");
    memset(&nfa[nfa_n], 0, sizeof(NState));
    nfa[nfa_n].tok = -1; nfa[nfa_n].cs_to = -1;
    return nfa_n++;
}
static void add_eps(int a, int b)
{
    if (nfa[a].neps >= 2) die("trop de transitions epsilon");
    nfa[a].eps[nfa[a].neps++] = b;
}
static void cs_set(uint64_t *cs, int c) { cs[c >> 6] |= 1ULL << (c & 63); }
static int  cs_has(const uint64_t *cs, int c) { return (cs[c >> 6] >> (c & 63)) & 1; }

typedef struct { int s, e; } Frag;

static const char *rp, *rsrc;
static void re_error(const char *m)
{ fprintf(stderr, "erreur dans l'ER '%s' : %s\n", rsrc, m); exit(1); }

static Frag f_set(const uint64_t *cs)
{
    Frag f; f.s = new_state(); f.e = new_state();
    nfa[f.s].cs[0] = cs[0]; nfa[f.s].cs[1] = cs[1];
    nfa[f.s].has_cs = 1; nfa[f.s].cs_to = f.e;
    return f;
}
static Frag f_cat(Frag a, Frag b) { add_eps(a.e, b.s); Frag f = {a.s, b.e}; return f; }
static Frag f_alt(Frag a, Frag b)
{
    Frag f; f.s = new_state(); f.e = new_state();
    add_eps(f.s, a.s); add_eps(f.s, b.s); add_eps(a.e, f.e); add_eps(b.e, f.e);
    return f;
}
static Frag f_star(Frag a)
{
    Frag f; f.s = new_state(); f.e = new_state();
    add_eps(f.s, a.s); add_eps(f.s, f.e); add_eps(a.e, a.s); add_eps(a.e, f.e);
    return f;
}
static Frag f_plus(Frag a)
{
    Frag f; f.s = new_state(); f.e = new_state();
    add_eps(f.s, a.s); add_eps(a.e, a.s); add_eps(a.e, f.e);
    return f;
}
static Frag f_opt(Frag a)
{
    Frag f; f.s = new_state(); f.e = new_state();
    add_eps(f.s, a.s); add_eps(f.s, f.e); add_eps(a.e, f.e);
    return f;
}

static int get_char(void)            /* caractere (eventuellement echappe) */
{
    int c = (unsigned char)*rp++;
    if (c == 0) re_error("fin inattendue");
    if (c == '\\') {
        c = (unsigned char)*rp++;
        switch (c) {
            case 0:   re_error("'\\' en fin d'ER");
            case 'n': return '\n';
            case 't': return '\t';
            case 'r': return '\r';
            default:  return c;
        }
    }
    return c;
}

static Frag parse_alt(void);

static Frag parse_atom(void)
{
    uint64_t cs[2] = {0, 0};
    int c = (unsigned char)*rp;
    if (c == '(') {
        rp++;
        Frag f = parse_alt();
        if (*rp != ')') re_error("')' manquante");
        rp++;
        return f;
    }
    if (c == '[') {
        rp++;
        int neg = 0;
        if (*rp == '^') { neg = 1; rp++; }
        while (*rp && *rp != ']') {
            int lo = get_char(), hi = lo;
            if (*rp == '-' && rp[1] && rp[1] != ']') { rp++; hi = get_char(); }
            if (hi < lo) re_error("intervalle invalide");
            for (int x = lo; x <= hi && x < NSYM; x++) cs_set(cs, x);
        }
        if (*rp != ']') re_error("']' manquant");
        rp++;
        if (neg) { for (int x = 0; x < NSYM; x++) { if (cs_has(cs, x)) cs[x>>6] &= ~(1ULL << (x&63)); else cs_set(cs, x); } }
        return f_set(cs);
    }
    if (c == '.') {
        rp++;
        for (int x = 0; x < NSYM; x++) if (x != '\n') cs_set(cs, x);
        return f_set(cs);
    }
    if (c == 0 || c == ')' || c == '|' || c == '*' || c == '+' || c == '?')
        re_error("operande attendu");
    cs_set(cs, get_char());
    return f_set(cs);
}
static Frag parse_factor(void)
{
    Frag f = parse_atom();
    while (*rp == '*' || *rp == '+' || *rp == '?') {
        if (*rp == '*') f = f_star(f);
        else if (*rp == '+') f = f_plus(f);
        else f = f_opt(f);
        rp++;
    }
    return f;
}
static Frag parse_term(void)
{
    Frag f = parse_factor();
    while (*rp && *rp != '|' && *rp != ')') f = f_cat(f, parse_factor());
    return f;
}
static Frag parse_alt(void)
{
    Frag f = parse_term();
    while (*rp == '|') { rp++; f = f_alt(f, parse_term()); }
    return f;
}

static void build_nfa(void)
{
    int root = -1;
    for (int i = 0; i < NTOK; i++) {
        rsrc = rp = defs[i].re;
        Frag f = parse_alt();
        if (*rp) re_error("caractere inattendu");
        nfa[f.e].tok = i;                       /* etat final du lexeme i */
        if (root < 0) root = f.s;
        else { int n = new_state(); add_eps(n, root); add_eps(n, f.s); root = n; }
    }
    nfa_start = root;
}

/* ------------------------------------------------------------------ */
/*  3. AFN -> AFD (construction des sous-ensembles)                    */
/* ------------------------------------------------------------------ */
static int W;                                  /* mots de 64 bits / ensemble */
static uint64_t *dset[MAX_DFA];
static int dtrans[MAX_DFA][NSYM], dacc[MAX_DFA], dn = 0;

static int  bit(const uint64_t *s, int i) { return (s[i >> 6] >> (i & 63)) & 1; }
static void setbit(uint64_t *s, int i)    { s[i >> 6] |= 1ULL << (i & 63); }

static void closure(uint64_t *set)             /* epsilon-fermeture */
{
    static int stack[MAX_NFA]; int sp = 0;
    for (int i = 0; i < nfa_n; i++) if (bit(set, i)) stack[sp++] = i;
    while (sp) {
        int s = stack[--sp];
        for (int k = 0; k < nfa[s].neps; k++) {
            int t = nfa[s].eps[k];
            if (!bit(set, t)) { setbit(set, t); stack[sp++] = t; }
        }
    }
}
static int dfa_find_or_add(const uint64_t *set)
{
    for (int i = 0; i < dn; i++) if (memcmp(dset[i], set, W * 8) == 0) return i;
    if (dn >= MAX_DFA) die("AFD trop grand");
    dset[dn] = malloc(W * 8);
    memcpy(dset[dn], set, W * 8);
    return dn++;
}
static void build_dfa(void)
{
    W = (nfa_n + 63) / 64;
    uint64_t *tmp = calloc(W, 8);
    setbit(tmp, nfa_start); closure(tmp);
    dfa_find_or_add(tmp);
    for (int i = 0; i < dn; i++) {
        dacc[i] = -1;                           /* final : plus petit indice = priorite */
        for (int s = 0; s < nfa_n; s++)
            if (bit(dset[i], s) && nfa[s].tok >= 0 && (dacc[i] < 0 || nfa[s].tok < dacc[i]))
                dacc[i] = nfa[s].tok;
        for (int c = 0; c < NSYM; c++) {
            memset(tmp, 0, W * 8);
            int any = 0;
            for (int s = 0; s < nfa_n; s++)
                if (bit(dset[i], s) && nfa[s].has_cs && cs_has(nfa[s].cs, c)) {
                    setbit(tmp, nfa[s].cs_to); any = 1;
                }
            if (!any) { dtrans[i][c] = -1; continue; }
            closure(tmp);
            dtrans[i][c] = dfa_find_or_add(tmp);
        }
    }
    free(tmp);
}

/* ------------------------------------------------------------------ */
/*  4. Minimisation (partition de Moore)                               */
/* ------------------------------------------------------------------ */
static int mtrans[MAX_DFA][NSYM], macc[MAX_DFA], mn, mstart;

static void minimize(void)
{
    static int cls[MAX_DFA], ncls[MAX_DFA], rep[MAX_DFA], tokcls[NTOK + 1];
    int nc = 0;
    for (int i = 0; i <= NTOK; i++) tokcls[i] = -1;
    for (int s = 0; s < dn; s++) {
        int k = dacc[s] + 1;
        if (tokcls[k] < 0) tokcls[k] = nc++;
        cls[s] = tokcls[k];
    }
    for (;;) {
        int n2 = 0;
        for (int s = 0; s < dn; s++) {
            int found = -1;
            for (int r = 0; r < n2 && found < 0; r++) {
                int q = rep[r];
                if (cls[q] != cls[s]) continue;
                int same = 1;
                for (int c = 0; c < NSYM && same; c++) {
                    int a = dtrans[q][c], b = dtrans[s][c];
                    if ((a < 0 ? -1 : cls[a]) != (b < 0 ? -1 : cls[b])) same = 0;
                }
                if (same) found = r;
            }
            if (found < 0) { rep[n2] = s; found = n2++; }
            ncls[s] = found;
        }
        int stable = (n2 == nc);
        memcpy(cls, ncls, sizeof(int) * dn);
        nc = n2;
        if (stable) break;
    }
    mn = nc; mstart = cls[0];
    for (int r = 0; r < mn; r++) {
        macc[r] = dacc[rep[r]];
        for (int c = 0; c < NSYM; c++) {
            int t = dtrans[rep[r]][c];
            mtrans[r][c] = t < 0 ? -1 : cls[t];
        }
    }
}

static void print_char(int c)
{
    if (c == '\n') printf("\\n"); else if (c == '\t') printf("\\t");
    else if (c == '\r') printf("\\r");
    else if (c < 32 || c == 127) printf("\\x%02X", c);
    else putchar(c);
}
static void dump_dfa(void)
{
    printf("\n=========== AFD MINIMAL (%d etats, etat initial q%d) ===========\n", mn, mstart);
    for (int s = 0; s < mn; s++) {
        printf("q%d%s", s, s == mstart ? " [initial]" : "");
        if (macc[s] >= 0) printf(" [final : %s]", defs[macc[s]].name);
        printf("\n");
        int done[MAX_DFA] = {0};
        for (int c = 0; c < NSYM; c++) {
            int t = mtrans[s][c];
            if (t < 0 || done[t]) continue;
            done[t] = 1;
            printf("    ");
            int first = 1;
            for (int a = 0; a < NSYM; ) {
                if (mtrans[s][a] != t) { a++; continue; }
                int b = a; while (b + 1 < NSYM && mtrans[s][b + 1] == t) b++;
                if (!first) printf(",");
                first = 0; print_char(a);
                if (b > a) { printf("-"); print_char(b); }
                a = b + 1;
            }
            printf("  ->  q%d\n", t);
        }
    }
}

/* ------------------------------------------------------------------ */
/*  5. Table des symboles (identificateurs)                            */
/* ------------------------------------------------------------------ */
typedef struct { char name[MAX_ID_LEN + 1]; int line, col, occ; } Sym;
static Sym symtab[1024]; static int nsym = 0;

static void sym_insert(const char *name, int line, int col)
{
    for (int i = 0; i < nsym; i++) if (!strcmp(symtab[i].name, name)) { symtab[i].occ++; return; }
    if (nsym >= 1024) die("table des symboles pleine");
    strcpy(symtab[nsym].name, name);
    symtab[nsym].line = line; symtab[nsym].col = col; symtab[nsym].occ = 1; nsym++;
}

/* ------------------------------------------------------------------ */
/*  6. Scanner pilote par l'AFD (plus long prefixe)                    */
/* ------------------------------------------------------------------ */
static const char *source_name = "Test";
static char *src; static long srclen;
static int line_no = 1, col_no = 1, error_count = 0, token_count = 0;
static int line_has_token = 0, after_comment = 0;

static void lex_error(int line, int col, const char *fmt, ...)
{
    va_list ap; fflush(stdout);
    fprintf(stderr, "File \"%s\", line %d, character %d: lexical error: ", source_name, line, col);
    va_start(ap, fmt); vfprintf(stderr, fmt, ap); va_end(ap);
    fputc('\n', stderr); error_count++;
}
static void advance(const char *p, int n)
{
    for (int i = 0; i < n; i++) {
        if (p[i] == '\n') { line_no++; col_no = 1; }
        else if (p[i] == '\r') { if (p[i + 1] != '\n') { line_no++; col_no = 1; } }
        else col_no++;
    }
}
static int valid_string(const char *s, int len, int *dec)
{
    int n = 0;
    for (int i = 1; i < len - 1; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '\\') i++;
        else if (c < 32 || c > 126) return 0;
        n++;
    }
    *dec = n; return 1;
}
static void emit(const char *name, int l, int c, const char *txt, int len)
{
    token_count++; line_has_token = 1;
    printf("Line %-4d Col %-4d %-14s %.*s\n", l, c, name, len, txt);
}
static const char *reserved[] = {"program","variables","begin","endprogram","if","else",
                                 "endif","while","endwhile","repeat","endrepeat", NULL};

static void scan(void)
{
    long pos = 0;
    while (pos < srclen) {
        int st = mstart, last = -1; long lastend = pos;
        for (long i = pos; i < srclen; i++) {
            unsigned char c = (unsigned char)src[i];
            if (c >= NSYM) break;
            st = mtrans[st][c];
            if (st < 0) break;
            if (macc[st] >= 0) { last = macc[st]; lastend = i + 1; }
        }
        int tl = line_no, tc = col_no;
        const char *p = src + pos;

        if (!strncmp(p, "<!--", 4) && (last < 0 || defs[last].kind != K_COMMENT))
            last = -1;                                    /* commentaire jamais ferme */

        if (last < 0) {                                   /* aucun lexeme reconnu */
            int skip = 1;
            if (!strncmp(p, "<!--", 4)) {
                lex_error(tl, tc, "unclosed comment"); skip = (int)(srclen - pos);
            } else if (*p == '"') {
                lex_error(tl, tc, "unterminated string or invalid escape/character");
                while (pos + skip < srclen && p[skip] != '\n' && p[skip] != '\r') skip++;
            } else if ((unsigned char)*p >= 32 && (unsigned char)*p <= 126)
                lex_error(tl, tc, "invalid character '%c'", *p);
            else
                lex_error(tl, tc, "invalid character (code %d)", (unsigned char)*p);
            advance(p, skip); pos += skip; continue;
        }

        int len = (int)(lastend - pos);
        const TokDef *d = &defs[last];
        const char *name = d->name;

        if (d->kind == K_WS)      { advance(p, len); pos += len; continue; }
        if (d->kind == K_NL)      {
            if (line_has_token) { printf("Line %-4d Col %-4d NEWLINE\n", tl, tc); token_count++; }
            line_has_token = 0; after_comment = 0;
            advance(p, len); pos += len; continue;
        }
        if (d->kind == K_COMMENT) {
            if (line_has_token) lex_error(tl, tc, "a comment must start on its own line (no code before '<!--')");
            advance(p, len); pos += len; after_comment = 1; continue;
        }
        if (after_comment) {
            lex_error(tl, tc, "code is not allowed after the end of a comment on the same line");
            after_comment = 0;
        }
        int ok = 1;
        if (d->kind == K_HEADING && line_has_token) {
            lex_error(tl, tc, "heading must start the line"); ok = 0;
        }
        if (!strcmp(name, "INT") || !strcmp(name, "REAL")) {
            int extra = 0;
            while (isalnum((unsigned char)p[len + extra]) || p[len + extra] == '_') extra++;
            if (extra) {
                lex_error(tl, tc, "invalid token '%.*s' (identifier cannot start with a digit)", len + extra, p);
                len += extra; ok = 0;
            } else if (!strcmp(name, "INT")) {
                char buf[64]; snprintf(buf, sizeof buf, "%.*s", len, p);
                errno = 0; long v = strtol(buf, NULL, 10);
                if (errno == ERANGE || v > MAX_INT_VALUE) {
                    lex_error(tl, tc, "integer constant '%s' out of range (max %ld)", buf, MAX_INT_VALUE); ok = 0;
                }
            } else {
                char buf[128]; snprintf(buf, sizeof buf, "%.*s", len, p);
                if (strtod(buf, NULL) > MAX_REAL_VALUE) {
                    lex_error(tl, tc, "real constant '%s' out of range (max 10^12)", buf); ok = 0;
                }
            }
        } else if (!strcmp(name, "STRING")) {
            int dec;
            if (!valid_string(p, len, &dec)) {
                lex_error(tl, tc, "invalid character in string (only printable ASCII allowed)"); ok = 0;
            } else if (dec > MAX_STRING_LEN) {
                lex_error(tl, tc, "string too long (%d characters, max %d)", dec, MAX_STRING_LEN); ok = 0;
            }
        } else if (!strcmp(name, "ID")) {
            for (int i = 0; reserved[i]; i++)
                if ((int)strlen(reserved[i]) == len && !strncmp(reserved[i], p, len)) {
                    lex_error(tl, tc, "reserved word '%s' cannot be used here (headings must start the line, e.g. '## %s')",
                              reserved[i], reserved[i]);
                    ok = 0; break;
                }
            if (ok && len > MAX_ID_LEN) {
                lex_error(tl, tc, "identifier '%.12s...' exceeds %d characters", p, MAX_ID_LEN); ok = 0;
            }
            if (ok) { char buf[MAX_ID_LEN + 1]; snprintf(buf, sizeof buf, "%.*s", len, p); sym_insert(buf, tl, tc); }
        } else if (!line_has_token && !strcmp(name, "MINUS")) name = "MARK";
        else if (!line_has_token && !strcmp(name, "GT"))      name = "PRINT";

        if (ok) emit(name, tl, tc, p, len);
        advance(p, len); pos += len;
    }
    if (line_has_token) { printf("Line %-4d Col %-4d NEWLINE\n", line_no, col_no); token_count++; }
}

int main(int argc, char **argv)
{
    int dump = 0;
    if (argc < 2) { fprintf(stderr, "Usage: %s fichier.mr [-d]\n", argv[0]); return 1; }
    if (argc > 2 && !strcmp(argv[2], "-d")) dump = 1;

    build_nfa();  build_dfa();  minimize();
    printf("AFN : %d etats | AFD : %d etats | AFD minimal : %d etats | %d lexemes\n",
           nfa_n, dn, mn, NTOK);
    if (dump) dump_dfa();

    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror("Cannot open source file"); return 1; }
    fseek(f, 0, SEEK_END); srclen = ftell(f); fseek(f, 0, SEEK_SET);
    src = malloc(srclen + 2);
    if (fread(src, 1, srclen, f) != (size_t)srclen) die("lecture impossible");
    src[srclen] = 0; fclose(f);
    source_name = argv[1];

    printf("\n========== MARKRUN LEXICAL ANALYSIS ==========\n\n");
    scan();
    printf("\n========== END OF LEXICAL ANALYSIS ==========\n");
    printf("Tokens: %d   Lexical errors: %d\n", token_count, error_count);
    printf("\n================ SYMBOL TABLE (%d entries) ================\n", nsym);
    printf("%-4s %-32s %-9s %-4s\n", "No", "Name", "Line:Col", "Occ");
    for (int i = 0; i < nsym; i++) {
        char pos[24]; snprintf(pos, sizeof pos, "%d:%d", symtab[i].line, symtab[i].col);
        printf("%-4d %-32s %-9s %-4d\n", i + 1, symtab[i].name, pos, symtab[i].occ);
    }
    return error_count ? 1 : 0;
}
