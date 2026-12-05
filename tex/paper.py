#!/usr/bin/env python3
"""Generator for the LaTeX papers in research/publication/<slug>/paper/.

  paper.py new <slug> --title "..." [--author "..."] [--date "..."]
      Create <slug>/paper/ from tex/template (main.tex, sections/, references.bib, Makefile).

  paper.py md2tex <markdown> <slug> [--force]
      Convert a Markdown draft (LaTeX math in $...$, numbered "## N. Title" sections, statements written as
      "**Theorem 1.1** (title)**.**", proofs as "*Proof.* ... $\\square$") into sections/NN-<name>.tex and
      sections/order.tex. The result is a first draft: check environments, citations and cross references by hand.

Run from research/publication/ (the Makefile does this: `make new SLUG=...`, `make md2tex SLUG=... SRC=...`).
"""

import argparse
import datetime
import re
import shutil
import subprocess
import sys
from pathlib import Path

PUB = Path(__file__).resolve().parent.parent
TEMPLATE = PUB / "tex" / "template"

KINDS = ["Theorem", "Proposition", "Lemma", "Corollary", "Conjecture", "Definition", "Remark"]
LABEL_PREFIX = {"Theorem": "thm", "Proposition": "prop", "Lemma": "lem", "Corollary": "cor",
                "Conjecture": "conj", "Definition": "def", "Remark": "rem"}


def cmd_new(args):
    target = PUB / args.slug / "paper"
    if target.exists():
        sys.exit(f"{target} exists")
    shutil.copytree(TEMPLATE, target)
    date = args.date or datetime.date.today().strftime("%B %-d, %Y")
    main = target / "main.tex"
    text = main.read_text()
    for key, value in (("@TITLE@", args.title), ("@AUTHOR@", args.author), ("@DATE@", date)):
        text = text.replace(key, value)
    main.write_text(text)
    print(f"created {target.relative_to(PUB)}; build with `make -C {target.relative_to(PUB)}`")


def pandoc(markdown: str) -> str:
    result = subprocess.run(
        ["pandoc", "-f", "markdown+tex_math_dollars+raw_tex-smart", "-t", "latex", "--wrap=preserve"],
        input=markdown, capture_output=True, text=True, check=True)
    return result.stdout


def split_balanced(s: str, start: int):
    """s[start] == '('; return the index after the matching ')'."""
    depth = 0
    for i in range(start, len(s)):
        if s[i] == "(":
            depth += 1
        elif s[i] == ")":
            depth -= 1
            if depth == 0:
                return i + 1
    return -1


def convert_citations(tex: str) -> str:
    # pandoc escapes [BW, Conjecture 3.15] as {[}BW, Conjecture 3.15{]}
    tex = re.sub(r"\{\[\}([A-Z][A-Za-z]{0,5}),\s*([^{}\[\]]+?)\{\]\}", r"\\cite[\2]{\1}", tex)
    tex = re.sub(r"\{\[\}([A-Z][A-Za-z]{0,5})\{\]\}", r"\\cite{\1}", tex)
    return tex


HEAD = re.compile(r"^\\textbf\{(" + "|".join(KINDS) + r") ([0-9][0-9.]*?)\.?\}")
CONTINUATION = re.compile(r"^(?:\((?:[a-z]|i{1,3}|iv|v)\)|\\begin\{enumerate\})")


def convert_environments(tex: str) -> str:
    paras = re.split(r"\n\s*\n", tex.strip())
    out, i = [], 0
    while i < len(paras):
        p = paras[i]
        m = HEAD.match(p)
        if m:
            kind, num = m.group(1), m.group(2)
            rest = p[m.end():].lstrip()
            title = ""
            if rest.startswith("("):
                end = split_balanced(rest, 0)
                if end > 0:
                    title = rest[1:end - 1]
                    rest = rest[end:]
            rest = re.sub(r"^\s*\\textbf\{\.\}\s*", "", rest)
            body = [rest]
            while i + 1 < len(paras) and CONTINUATION.match(paras[i + 1]):
                i += 1
                body.append(paras[i])
            env = kind.lower()
            opt = f"[{{{title}}}]" if title else ""
            label = f"\\label{{{LABEL_PREFIX[kind]}:{num}}}"
            out.append(f"\\begin{{{env}}}{opt}{label}\n" + "\n\n".join(body).strip() + f"\n\\end{{{env}}}")
        elif p.startswith("\\emph{Proof"):
            m2 = re.match(r"^\\emph\{(Proof[^}]*?)\.?\}\s*", p)
            name = m2.group(1)
            opt = "" if name == "Proof" else f"[{name}]"
            body = [p[m2.end():]]
            while "\\square" not in body[-1] and i + 1 < len(paras):
                i += 1
                body.append(paras[i])
            text = "\n\n".join(body)
            text = re.sub(r"\s*(\\\(\\square\\\)|\$\\square\$)\s*$", "", text)  # inline end mark
            text = re.sub(r"\s*(\\qquad|\\quad)?\s*\\square\s*(\\\])", r"\2", text)  # end mark inside display
            text = text.rstrip()
            out.append(f"\\begin{{proof}}{opt}\n{text}\n\\end{{proof}}")
        elif REMARK.match(p):
            m3 = REMARK.match(p)
            title = (m3.group(1) or "").strip().rstrip(".")
            rest = p[m3.end():]
            if rest.startswith("("):  # "\textbf{6.4. Computations} (...)\textbf{.}"
                end = split_balanced(rest, 0)
                title = f"{title} {rest[:end]}".strip()
                rest = re.sub(r"^\s*\\textbf\{\.\}", "", rest[end:])
            opt = f"[{{{title}}}]" if title else ""
            out.append(f"\\begin{{remark}}{opt}\n{rest.strip()}\n\\end{{remark}}")
        elif RUNIN.match(p):
            m4 = RUNIN.match(p)
            out.append(f"\\paragraph{{{m4.group(1)}}}" + p[m4.end():])
        else:
            out.append(p)
        i += 1
    return "\n\n".join(out) + "\n"


REMARK = re.compile(r"^\\textbf\{[0-9]+\.[0-9]+\.\s*([^}]*)\}\s*")
RUNIN = re.compile(r"^\\textbf\{([A-Z][^}]{0,60}\.)\}\s*")
REFKINDS = {"Theorem": "thm", "Theorems": "thm", "Proposition": "prop", "Propositions": "prop", "Lemma": "lem",
            "Lemmas": "lem", "Corollary": "cor", "Corollaries": "cor", "Remark": "rem", "Remarks": "rem"}


def link_refs(tex: str, labels: set) -> str:
    """Turn "Lemma 3.4", "Lemmas 3.1 to 3.3", "Section 2" into \\ref links (outside \\cite[...] and labels)."""
    def one(kind_prefix, num):
        key = f"{kind_prefix}:{num}"
        return f"~\\ref{{{key}}}" if key in labels else f" {num}"

    def repl(m):
        word, a, sep, b = m.group(1), m.group(2), m.group(3), m.group(4)
        if word == "Section":
            key = f"sec:{a}"
            return f"Section~\\ref{{{key}}}" if key in labels else m.group(0)
        prefix = REFKINDS[word]
        out = word + one(prefix, a)
        if b:
            out += sep.rstrip() + one(prefix, b)
        return out

    pattern = re.compile(r"(?<![\\[{])\b(Theorems?|Propositions?|Lemmas?|Corollar(?:y|ies)|Remarks?|Section) "
                         r"([0-9]+(?:\.[0-9]+)?)(?:( to | and |, )([0-9]+\.[0-9]+))?(?![0-9])")
    parts = re.split(r"(\\cite\[[^\]]*\]\{[^}]*\}|\\label\{[^}]*\}|\\begin\{[a-z]+\}\[\{[^\n]*?\}\])", tex)
    for k in range(0, len(parts), 2):
        parts[k] = pattern.sub(repl, parts[k])
    return "".join(parts)


def slugify(title: str) -> str:
    s = re.sub(r"\$[^$]*\$", "", title)
    s = re.sub(r"[^A-Za-z0-9]+", "-", s).strip("-").lower()
    return s or "section"


def cmd_md2tex(args):
    src = Path(args.markdown).resolve()
    target = PUB / args.slug / "paper" / "sections"
    if not target.exists():
        sys.exit(f"{target} missing; run `paper.py new {args.slug}` first")
    text = src.read_text()
    text = re.sub(r"^~~", "", text.strip())  # whole-file strikethrough wrapper
    text = re.sub(r"~~$", "", text)
    parts = re.split(r"^## +", text, flags=re.M)
    front, sections = parts[0], parts[1:]
    existing = [p for p in target.glob("*.tex") if p.name != "order.tex"]
    if existing and not args.force:
        sys.exit(f"{target} already has sections; use --force to overwrite")
    for p in existing:
        p.unlink()
    (target / "front.md.txt").write_text(front)
    order, files = [], []
    for n, sec in enumerate(sections, start=1):
        head, _, body = sec.partition("\n")
        title = re.sub(r"^[0-9]+\.\s*", "", head.strip())
        name = f"{n:02d}-{slugify(title)}"
        title_tex = pandoc(title).strip()
        body_tex = convert_environments(convert_citations(pandoc(body)))
        files.append((name, f"\\section{{{title_tex}}}\\label{{sec:{n}}}\n\n{body_tex}"))
        order.append(f"\\input{{sections/{name}}}")
    labels = set(re.findall(r"\\label\{([^}]*)\}", "".join(t for _, t in files)))
    for name, tex in files:
        (target / f"{name}.tex").write_text(link_refs(tex, labels))
    (target / "order.tex").write_text("\n".join(order) + "\n")
    print(f"wrote {len(sections)} sections to {target.relative_to(PUB)}; front matter kept in front.md.txt")


def pdf_name(main_tex: str) -> str:
    """File name for the PDF, from \\title{...} in main.tex: words joined by '-', punctuation dropped."""
    text = Path(main_tex).read_text()
    m = re.search(r"\\title\{([^}]*)\}", text)
    title = m.group(1) if m else "paper"
    title = re.sub(r"\\[A-Za-z]+\s*", "", title)          # drop TeX commands
    title = re.sub(r"[^A-Za-z0-9.]+", "-", title).strip("-.")
    return title or "paper"


def cmd_pdfname(args):
    print(pdf_name(args.main_tex))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("new")
    a.add_argument("slug")
    a.add_argument("--title", required=True)
    a.add_argument("--author", default="Nils Juenemann")
    a.add_argument("--date")
    a.set_defaults(func=cmd_new)
    b = sub.add_parser("md2tex")
    b.add_argument("markdown")
    b.add_argument("slug")
    b.add_argument("--force", action="store_true")
    b.set_defaults(func=cmd_md2tex)
    c = sub.add_parser("pdfname")
    c.add_argument("main_tex")
    c.set_defaults(func=cmd_pdfname)
    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
