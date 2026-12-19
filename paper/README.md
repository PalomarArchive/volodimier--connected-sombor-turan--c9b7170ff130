# A sharp Turán bound for connected Sombor sums

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Theorem statements](../Challenge.lean) · [Verification](../Verification.md)

Page 1 states the problem and main inequality. Pages 2–4 prove it, including uniqueness and the sharp universal coefficient. Page 5 proves stability and sharpness of the square-root order. Page 6 connects the six assertions to their Lean declarations and lists the references.

The example on 100 vertices is checked in [StatementCheck.lean](../StatementCheck.lean). The six-vertex ranking is a separate calculation by [tests/six.py](../tests/six.py), which bounds the square roots by integer intervals. Further comparisons and limits of the priority search are in [Literature.md](../Literature.md).

## Rebuild

Run this two-pass build in this directory with pdfLaTeX, Latin Modern, AMS fonts, geometry, amsmath, amssymb, booktabs, xcolor, fancyhdr, microtype, TikZ and hyperref. The diagram is drawn directly in LaTeX.

~~~sh
export SOURCE_DATE_EPOCH=1797674400
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

The second pass resolves the PDF bookmarks. TeX and font versions may affect the PDF bytes.
