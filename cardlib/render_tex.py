# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Render one card to a standalone journal-grade AMS LaTeX monograph document."""
from cardlib.render_html import STATUS_LABEL, AX_LABEL
from cardlib.text import to_tex, tex_escape

LITERATE = {"→": r"$\to$", "←": r"$\leftarrow$", "↔": r"$\leftrightarrow$", "∀": r"$\forall$",
            "∃": r"$\exists$", "≤": r"$\le$", "≥": r"$\ge$", "≠": r"$\ne$", "×": r"$\times$",
            "·": r"$\cdot$", "—": "---", "–": "--", "ℝ": r"$\mathbb{R}$", "ℕ": r"$\mathbb{N}$",
            "ℤ": r"$\mathbb{Z}$", "ℚ": r"$\mathbb{Q}$", "ℂ": r"$\mathbb{C}$", "√": r"$\surd$",
            "π": r"$\pi$", "ρ": r"$\rho$", "χ": r"$\chi$", "ζ": r"$\zeta$", "Ω": r"$\Omega$",
            "ε": r"$\varepsilon$", "δ": r"$\delta$", "λ": r"$\lambda$", "ν": r"$\nu$", "σ": r"$\sigma$",
            "α": r"$\alpha$", "β": r"$\beta$", "γ": r"$\gamma$", "θ": r"$\theta$", "μ": r"$\mu$",
            "φ": r"$\varphi$", "ψ": r"$\psi$", "ω": r"$\omega$", "Δ": r"$\Delta$", "Λ": r"$\Lambda$",
            "∘": r"$\circ$", "≡": r"$\equiv$", "⊆": r"$\subseteq$", "∈": r"$\in$", "∉": r"$\notin$",
            "¬": r"$\neg$", "∧": r"$\wedge$", "∨": r"$\vee$", "²": r"$^2$", "³": r"$^3$",
            "⁻": r"$^{-}$", "¹": r"$^1$", "₀": r"$_0$", "₁": r"$_1$", "₂": r"$_2$", "₃": r"$_3$",
            "‖": r"$\|$", "∞": r"$\infty$", "≈": r"$\approx$", "⟨": r"$\langle$", "⟩": r"$\rangle$",
            "ö": r"\"o", "é": r"\'e", "ó": r"\'o", "ő": r"\H{o}", "‘": "'", "’": "'", "“": "\"", "”": "\""}

CLUSTER_MSC = {
    "Analytic & ERH": "Primary 11M26, 11M06; Secondary 68V20, 11N05",
    "Diophantine & Vojta": "Primary 11J97, 11G50; Secondary 68V20, 14G05",
    "Elliptic & Class Groups": "Primary 11G05, 11R29; Secondary 68V20, 11F80",
    "Higher Geometry & Shtukas": "Primary 14G05, 11G09; Secondary 68V20, 14K12",
    "Combinatorics & Dynamics": "Primary 11B37, 11B30; Secondary 68V20, 05D10",
    "Tensor Geometry": "Primary 53B20, 68Q17; Secondary 68V20, 15A69",
    "SBP Architecture": "Primary 68V20, 11Y99; Secondary 65G50, 30C15",
}

PREAMBLE = r"""% License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
% Copyright (c) 2026 kgrama. No patent license is granted.
\documentclass[11pt,a4paper,reqno]{amsart}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{microtype}
\usepackage{enumitem}
\usepackage{booktabs}
\usepackage{array}
\usepackage{listings,xcolor}
\usepackage{xurl}
\usepackage[pdfencoding=auto,psdextra]{hyperref}

\hypersetup{
  colorlinks=true,
  linkcolor=blue!55!black,
  citecolor=blue!55!black,
  urlcolor=blue!55!black
}
\emergencystretch=1.8em

\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}

\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{exercise}{Exercise}[section]

\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}

\newcommand{\cn}[1]{\texttt{\nolinkurl{#1}}}

\lstset{basicstyle=\ttfamily\footnotesize,breaklines=true,breakatwhitespace=false,
  columns=fullflexible,keepspaces=true,frame=single,rulecolor=\color{black!25},
  backgroundcolor=\color{black!3},xleftmargin=2pt,xrightmargin=2pt,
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


def _cn(s):
    return "\\cn{%s}" % str(s).replace("{", "").replace("}", "")


def document(card, facts):
    """Return journal-standard AMS LaTeX source for the card PDF."""
    is_exp = bool(card.get("explainer"))
    kind_lbl = ("SBP Explainer E%02d" % card["index"]) if is_exp else ("Statement Card \\#%02d" % card["index"])
    status_txt = STATUS_LABEL.get(card["status"], card["status"])
    msc = CLUSTER_MSC.get(card["cluster"], "Primary 68V20; Secondary 11M26, 11G50")
    short_title = tex_escape(card["id"][:42])

    o = [PREAMBLE.replace("%LITERATE%", _literate())]
    o.append("\\subjclass[2020]{%s}\n" % msc)
    o.append("\\keywords{SBP Formal Proof Engine, Rocq/Coq 9.1.1, %s, %s}\n"
             % (tex_escape(card["cluster"]), tex_escape(card["id"])))
    o.append("\\title[%s]{%s\\\\[4pt]{\\normalsize\\normalfont %s \\textperiodcentered{} %s \\textperiodcentered{} %s}}\n"
             % (short_title, to_tex(card["title"]), kind_lbl, tex_escape(card["cluster"]), status_txt))
    o.append("\\author{K.~Grama}\n\\date{Rocq/Coq 9.1.1 Formal Proof Verification Dossier}\n\n")
    o.append("\\begin{document}\n\\sloppy\n")

    # Structured abstract
    o.append("\\begin{abstract}\n")
    o.append("%s " % to_tex(card["coq_summary"]))
    o.append("%s\n" % to_tex(card["status_note"]))
    o.append("\\end{abstract}\n\n\\maketitle\n\n")

    # Section 1: Mathematical Formulation & Scope
    sec1 = "Architecture and Mathematical Formulation" if is_exp else "Classical Statement and Mathematical Context"
    o.append("\\section{%s}\n\n%s\n\n" % (sec1, to_tex(card["classical_statement"])))
    if card.get("literature"):
        o.append("\\begin{remark}[Bibliographic and Historical Context]\n%s\n\\end{remark}\n\n"
                 % to_tex(card["literature"]))

    if is_exp and card.get("detailed_overview"):
        o.append("\\subsection{Step-by-Step Architectural Specification}\n\n")
        for para in card["detailed_overview"]:
            o.append("%s\n\n" % to_tex(para))

    # Section 2: Formal Verification Audit & Scope Boundary
    mn = _main_node(card)
    mf = facts[mn["coq"]]
    o.append("\\section{Formal Verification Scope and Axiom Audit}\n\n")
    o.append("The deciding formal declaration for this dossier is %s (%s, line~%s; assumption footprint: \\emph{%s}). "
             % (_cn(mn["coq"]), _cn(mf["file"]), mf["line"], tex_escape(AX_LABEL[mf["ax"]])))
    o.append("The verified dependency closure spans %d machine-checked declaration(s) across %s.\n\n"
             % (len(card["nodes"]), ", ".join(_cn(m + ".v") for m in card["modules"])))

    cp = card.get("classical_paper")
    if cp:
        o.append("\\begin{remark}[Companion Monograph]\n%s (%s).\n\\end{remark}\n\n"
                 % (to_tex(cp["title"]), _cn(cp["pdf"])))
    if card.get("gap"):
        gap_lbl = "Scope and Bridge to Open Problems" if is_exp else "Scope Boundary Relative to the Classical Statement"
        o.append("\\begin{remark}[%s]\n%s\n\\end{remark}\n\n" % (gap_lbl, to_tex(card["gap"])))

    ex = card.get("expansion")
    if ex and ex["scope"]:
        o.append("\\subsection{Open Specialist Expansion Targets}\n")
        o.append("Target specialist domains: \\emph{%s}.\n\\begin{itemize}[leftmargin=1.8em]\n%s\\end{itemize}\n\n"
                 % (tex_escape(", ".join(ex["areas"])), "".join("  \\item %s\n" % to_tex(i) for i in ex["items"])))

    # Verification Audit Table
    o.append("\\begin{table}[ht]\n\\centering\n\\footnotesize\n")
    o.append("\\caption{Mechanical \\texttt{coqtop} \\texttt{Print Assumptions} audit for %s.}\n" % kind_lbl)
    o.append("\\begin{tabular}{@{}>{\\raggedright\\arraybackslash}p{0.8cm}"
             ">{\\raggedright\\arraybackslash}p{5.8cm}"
             ">{\\raggedright\\arraybackslash}p{4.3cm}"
             ">{\\raggedright\\arraybackslash}p{2.9cm}@{}}\n\\toprule\n")
    o.append("Node & Coq Declaration & Source Location & Axiom Footprint \\\\\n\\midrule\n")
    for nd in card["nodes"]:
        f = facts[nd["coq"]]
        o.append("%s & %s & %s:%s & %s \\\\\n\\addlinespace[2pt]\n"
                 % (tex_escape(nd["id"]), _cn(nd["coq"]), _cn(f["file"]), f["line"], tex_escape(AX_LABEL[f["ax"]])))
    o.append("\\bottomrule\n\\end{tabular}\n\\end{table}\n\n")

    # Section 3: Machine-Checked Dependency Chain
    o.append("\\section{Machine-Checked Dependency Chain}\n\n")
    for bi, band in enumerate(card["bands"]):
        o.append("\\subsection{%s}\n\n" % to_tex(band))
        for nd in (x for x in card["nodes"] if x["band"] == bi):
            f = facts[nd["coq"]]
            deps = ", ".join(d for d in nd["deps"]) or "none (root declaration)"
            ax_detail = (", ".join(_cn(a) for a in f.get("axioms", []))
                         if f.get("axioms") else "closed under the global context")
            o.append("\\noindent\\textbf{%s. %s} (%s, %s:%s).\\\\\n"
                     % (tex_escape(nd["id"]), to_tex(nd["label"]), _cn(nd["coq"]), _cn(f["file"]), f["line"]))
            o.append("{\\small\\emph{Prerequisites:} %s \\textperiodcentered{} \\emph{Transitive axioms:} %s.}\n\n"
                     % (tex_escape(deps), ax_detail))
            o.append("%s\n\n" % to_tex(nd["explain"]))
            o.append(_listing(f["src"]))
            o.append("\\medskip\n\n")

    # Section 4: Guided Exercises & Complete Solutions
    o.append("\\section{Guided Verification Exercises and Complete Solutions}\n\n")
    for pi, part in enumerate(card["parts"]):
        o.append("\\subsection{Part %d: %s}\n\n" % (pi + 1, to_tex(part)))
        for exi in (e for e in card["exercises"] if e["part"] == pi):
            o.append("\\begin{exercise}[%s: %s]\n" % (tex_escape(exi["id"]), to_tex(exi["title"])))
            o.append("{\\small\\emph{Verified Coq anchors:} %s.}\\\\[3pt]\n"
                     % ", ".join(_cn(r) for r in exi["coq"]))
            o.append("%s\n\\end{exercise}\n\n" % to_tex(exi["statement"]))
            o.append("\\noindent\\emph{Hint.} %s\n\n" % to_tex(exi["hint"]))
            o.append("\\begin{proof}[Solution]\n%s\n\\end{proof}\n\n" % to_tex(exi["solution"]))

    o.append("\\section*{AI Usage Disclosure}\n\n"
             "The SBP mathematical architecture, formalization design, and exact scoping of unconditional "
             "versus conditional or open statements in this verification dossier are due to the author. "
             "AI assistance was used in Rocq/Coq~9.1.1 proof engineering across the 332-module \\cn{engine/}, "
             "mechanical \\cn{coqtop} \\cn{Print Assumptions} auditing, guided exercise and solution drafting, "
             "and \\LaTeX{} typesetting. Every formal declaration cited above is machine-checked without "
             "\\cn{Admitted} proofs or custom axioms, and the author takes full responsibility for the final text.\n\n")
    o.append("\\end{document}\n")
    return "".join(o)
