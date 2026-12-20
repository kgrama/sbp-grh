# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Render one card to a standalone LaTeX document."""
from cardlib.render_html import STATUS_LABEL, AX_LABEL
from cardlib.text import to_tex, tex_escape

LITERATE = {"→": r"$\to$", "←": r"$\leftarrow$", "↔": r"$\leftrightarrow$", "∀": r"$\forall$",
            "∃": r"$\exists$", "≤": r"$\le$", "≥": r"$\ge$", "≠": r"$\ne$", "×": r"$\times$",
            "·": r"$\cdot$", "—": "---", "–": "--", "ℝ": r"$\mathbb{R}$", "ℕ": r"$\mathbb{N}$",
            "ℤ": r"$\mathbb{Z}$", "ℚ": r"$\mathbb{Q}$", "ℂ": r"$\mathbb{C}$", "√": r"$\surd$",
            "π": r"$\pi$", "ρ": r"$\rho$", "χ": r"$\chi$", "ζ": r"$\zeta$", "Ω": r"$\Omega$",
            "ε": r"$\varepsilon$", "δ": r"$\delta$", "λ": r"$\lambda$", "ν": r"$\nu$", "σ": r"$\sigma$",
            "α": r"$\alpha$", "β": r"$\beta$", "γ": r"$\gamma$", "θ": r"$\theta$", "μ": r"$\mu$",
            "∘": r"$\circ$", "≡": r"$\equiv$", "⊆": r"$\subseteq$", "∈": r"$\in$", "¬": r"$\neg$",
            "∧": r"$\wedge$", "∨": r"$\vee$", "²": r"$^2$", "³": r"$^3$", "⁻": r"$^{-}$", "¹": r"$^1$",
            "‖": r"$\|$", "∞": r"$\infty$", "≈": r"$\approx$", "⟨": r"$\langle$", "⟩": r"$\rangle$",
            "ö": r"\"o", "é": r"\'e", "ő": r"\H{o}", "‘": "'", "’": "'", "“": "\"", "”": "\""}

PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=2.3cm]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{listings,xcolor}
\usepackage[hidelinks]{hyperref}
\setlength{\parindent}{0pt}\setlength{\parskip}{5pt}
\lstset{basicstyle=\ttfamily\footnotesize,breaklines=true,columns=fullflexible,keepspaces=true,
  frame=single,rulecolor=\color{black!25},backgroundcolor=\color{black!3},
  extendedchars=true,inputencoding=utf8,
  literate=%LITERATE%}
"""


def _literate():
    return "".join("{%s}{{%s}}1" % (k, v) for k, v in LITERATE.items())


def unknown_chars(src):
    """Non-ASCII characters in Coq source without a literate mapping."""
    return sorted({c for c in src if ord(c) > 127 and c not in LITERATE})


def _listing(src):
    return "\\begin{lstlisting}\n" + src.replace("\\end{lstlisting}", "") + "\n\\end{lstlisting}\n"


def _main_node(card):
    mid = card.get("main_node")
    for n in card["nodes"]:
        if n["id"] == mid:
            return n
    return card["nodes"][-1]


def document(card, facts):
    """Return LaTeX source for the card PDF."""
    is_exp = bool(card.get("explainer"))
    o = [PREAMBLE.replace("%LITERATE%", _literate()), "\\begin{document}\n\\sloppy\n"]
    o.append("{\\Large\\bfseries %s}\\\\[2pt]\n" % to_tex(card["title"]))
    kind_lbl = ("SBP Explainer E%02d" % card["index"]) if is_exp else ("Card \\#%02d" % card["index"])
    o.append("{\\small %s \\textperiodcentered{} %s \\textperiodcentered{} %s}\n\n"
             % (kind_lbl, tex_escape(card["cluster"]), STATUS_LABEL.get(card["status"], card["status"])))
    first_sec = "Concept and architecture" if is_exp else "Classical statement"
    o.append("\\section*{%s}\n%s\n" % (first_sec, to_tex(card["classical_statement"])))
    if card.get("literature"):
        o.append("\\paragraph{Literature.} %s\n" % to_tex(card["literature"]))
    o.append("\\section*{What the Coq engine proves}\n%s\n\n%s\n" % (to_tex(card["coq_summary"]),
                                                                 to_tex(card["status_note"])))
    if is_exp and card.get("detailed_overview"):
        o.append("\\subsection*{Step-by-step architecture guide}\n")
        for para in card["detailed_overview"]:
            o.append("%s\n\n" % to_tex(para))
    mn = _main_node(card)
    mf = facts[mn["coq"]]
    o.append("\\paragraph{Deciding Coq declaration.} \\texttt{%s} (\\texttt{%s}:%s; %s).\n"
             % (tex_escape(mn["coq"]), tex_escape(mf["file"]), mf["line"], AX_LABEL[mf["ax"]]))
    cp = card.get("classical_paper")
    if cp:
        o.append("\\paragraph{Hand-solved classical companion.} %s (\\texttt{%s}).\n"
                 % (to_tex(cp["title"]), tex_escape(cp["pdf"])))
    if card.get("gap"):
        gap_lbl = "Scope and bridge to open problems." if is_exp else "Difference from the classical statement."
        o.append("\\paragraph{%s} %s\n" % (gap_lbl, to_tex(card["gap"])))
    ex = card.get("expansion")
    if ex and ex["scope"]:
        o.append("\\paragraph{Scope for specialist expansion.} Areas: %s.\n\\begin{itemize}\n%s\\end{itemize}\n"
                 % (tex_escape(", ".join(ex["areas"])), "".join("\\item %s\n" % to_tex(i) for i in ex["items"])))
    elif ex:
        o.append("\\paragraph{Scope for specialist expansion.} None identified.\n")
    o.append("\\paragraph{Coq modules.} %s\n" % ", ".join(
        "\\texttt{%s.v}" % tex_escape(m) for m in card["modules"]))
    o.append("\\section*{Dependency chain}\n")
    for bi, band in enumerate(card["bands"]):
        o.append("\\subsection*{%d. %s}\n" % (bi + 1, to_tex(band)))
        for nd in (x for x in card["nodes"] if x["band"] == bi):
            f = facts[nd["coq"]]
            deps = ", ".join(d for d in nd["deps"]) or "none"
            o.append("\\textbf{%s %s.} \\texttt{%s} (\\texttt{%s}:%s; %s). Uses: %s.\n\n%s\n"
                     % (nd["id"], to_tex(nd["label"]), tex_escape(nd["coq"]), tex_escape(f["file"]),
                        f["line"], AX_LABEL[f["ax"]], tex_escape(deps), to_tex(nd["explain"])))
            o.append(_listing(f["src"]))
    o.append("\\section*{Exercises}\n")
    for pi, part in enumerate(card["parts"]):
        o.append("\\subsection*{Part %d. %s}\n" % (pi + 1, to_tex(part)))
        for ex in (e for e in card["exercises"] if e["part"] == pi):
            o.append("\\paragraph{%s %s.} {\\small (Coq: %s)}\n\n%s\n\n" % (
                ex["id"], to_tex(ex["title"]), ", ".join("\\texttt{%s}" % tex_escape(r) for r in ex["coq"]),
                to_tex(ex["statement"])))
            o.append("\\emph{Hint.} %s\n\n" % to_tex(ex["hint"]))
            o.append("\\emph{Solution.} %s\n\n" % to_tex(ex["solution"]))
    o.append("\\end{document}\n")
    return "".join(o)
