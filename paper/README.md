# A sharp Turán bound for connected Sombor sums

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Theorem statements](../Challenge.lean) · [Verification](../Verification.md)

Page 1 states the problem and main inequality. Pages 2–4 prove it, including uniqueness and the sharp universal coefficient. Page 5 proves stability and sharpness of the square-root order. Page 6 states the exact uniform edit bound for small relative losses and proves its sharpness. Pages 7–9 prove the upper bound. Page 7 maps all eight assertions to Lean, and page 10 compares the results with earlier work.

The example on 100 vertices is checked in [StatementCheck.lean](../StatementCheck.lean). The independent [200-vertex proof](../tests/Profile200.lean) checks the score ratio, both edit estimates and the minimum over all relabellings. The six-vertex ranking is a separate calculation by [tests/six.py](../tests/six.py), which bounds the square roots by integer intervals. Further comparisons and limits of the priority search are in [Literature.md](../Literature.md).

## Rebuild

Run this two-pass build in this directory with pdfLaTeX, Latin Modern, AMS fonts, geometry, amsmath, amssymb, booktabs, xcolor, fancyhdr, microtype, TikZ and hyperref. The diagrams are drawn directly in LaTeX.

~~~sh
export SOURCE_DATE_EPOCH=1797674400
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

The second pass resolves the PDF bookmarks. TeX and font versions may affect the PDF bytes.
