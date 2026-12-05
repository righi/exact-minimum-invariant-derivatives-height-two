# usage: python3 -I leanscan.py FILE...  -> FILE:LINE:TOKEN:source-line for every hit in code
# (block comments /- ... -/ incl. docstrings, nested; line comments --; string and char
# literals are blanked out first; identifiers such as `sorryAx` or `axioms` do not match)
import re, sys
TOKENS = ["sorry", "admit", "axiom", "native_decide", "ofReduceBool", "ofReduceNat",
          "trustCompiler", "skipKernelTC", "implemented_by", "extern", "unsafe", "addDecl"]
TOK = re.compile(r"(?<![\w'])(" + "|".join(TOKENS) + r")(?![\w'!?])")
def strip(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i): depth += 1; out.append("  "); i += 2
            elif src.startswith("-/", i): depth -= 1; out.append("  "); i += 2
            else: out.append("\n" if c == "\n" else " "); i += 1
        elif src.startswith("/-", i): depth = 1; out.append("  "); i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(re.sub(r"[^\n]", " ", src[i:j + 1])); i = j + 1
        elif c == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_'!?.")):
            m = re.match(r"'(\\.[^']*|[^\\'])'", src[i:])
            if m: out.append(" " * len(m.group(0))); i += len(m.group(0))
            else: out.append(c); i += 1
        else: out.append(c); i += 1
    return "".join(out)
hits = 0
for f in sys.argv[1:]:
    src = open(f, encoding="utf-8").read()
    code, raw = strip(src).split("\n"), src.split("\n")
    for k, line in enumerate(code, 1):
        for m in TOK.finditer(line):
            hits += 1; print(f"{f}:{k}:{m.group(1)}:{raw[k-1].strip()}")
print(f"# {hits} hit(s) in code, {len(sys.argv) - 1} file(s) scanned", file=sys.stderr)
