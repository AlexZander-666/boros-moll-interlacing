# The consecutive-degree question

Fix the order of the Turán transform at one. Does the new row have one zero between each pair of old zeros and one in each exterior gap on the negative axis? The [manuscript](../paper/main.pdf) gives an affirmative answer for every positive degree.

The key test concerns the sign of the next row at a zero of the old row. After substituting $X=-\tan^2(\phi/2)$ and scaling by a positive factor, call the old row $G_n$. Pair $G_n$ first with its angular derivative and then with a scaled difference of $G_{n+1}$ and $\cos(\phi)G_n$. The two vectors have a shared first coordinate. Uniform estimates place them, after scaling, closer to a common vector than that vector is to zero. This forces the same vertical sign at an old root. The alternating signs then use up the full degree of the new polynomial.

Sections 2–3 derive the integral and the comparison. Sections 4–6 control the error for all $n\ge513$, with exact polynomial inequalities on continuous parameter boxes. Section 7 supplies the initial rows by rational isolation. Section 8 gives the Lean statement and the [independent checks](REPRODUCIBILITY.md). The two data appendices in the PDF are plain text.

The main question for comparison with earlier work is whether the consecutive-degree sign can be deduced directly from the weighted derivative expansion of Xie and Zhang, or from a known interlacing criterion.
