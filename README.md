# Strict Interlacing of Consecutive First Turán Transforms of the Boros–Moll Polynomials

[Research manuscript (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Expert summary](docs/SUMMARY.md) · [Lean theorem](verification/S/Final.lean) · [Reproduction guide](docs/REPRODUCIBILITY.md)

**Bowen Zuo and Xiaojuan Luo**

East China University of Science and Technology

Correspondence to Xiaojuan Luo, luoxj@ecust.edu.cn

**Version 1.0.0, 19 December 2026.** No external peer review or priority is claimed.

For $n\ge 1$ put

$$d_i(n)=4^{-n}\sum_{k=i}^n 2^k\binom{2n-2k}{n-k}\binom{n+k}{k}\binom{k}{i},\qquad M_n(X)=\sum_{i=0}^n(d_i(n)^2-d_{i-1}(n)d_{i+1}(n))X^i,$$

where $d_i(n)=0$ outside the row. The $n$ zeros of $M_n$ are simple and negative. In increasing order they satisfy

$$\mu_{n+1,j}<\mu_{n,j}<\mu_{n+1,j+1}\quad(1\le j\le n).$$

[Xie and Zhang, Theorem 1.1](https://arxiv.org/abs/2609.20653v1) compare the transformed row with a Narayana polynomial of the same degree. Their Corollary 1.2 settles infinite log-concavity. Here we compare two successive input degrees, keeping the transform order equal to one. See the [scope and attribution notes](docs/MATHEMATICAL-SCOPE.md).

## Proof and checks

A common integral representation compares an angular derivative with a difference of successive rows. At an old zero, both vectors are vertical. A uniform estimate places them in one open disc tangent to the origin, forcing equal signs. The argument works for every lower degree from 513 on. Exact rational brackets handle the 512 earlier pairs.

The [Lean sources](verification/S/) include the original coefficient sum and boundary conventions. The two entry points are `BorosMoll.adjacent_strict` and `BorosMoll.original_coefficients_and_roots`. The second spells out both degrees, the multiplicities and the strict inequalities. From the root, use the following checks on Linux with Python 3.12.3 and GNU coreutils.

    sha256sum --quiet -c SHA256SUMS
    cd verification
    python3 -IB check.py
    python3 -B certificates/finite.py
    python3 -B certificates/exact.py

The [full guide](docs/REPRODUCIBILITY.md) explains the separate clean Lean build, external dependencies and scope of the historical kernel checks. From the paper directory run `bash build.sh` with pdfLaTeX, BibTeX, AMS classes, geometry, microtype, hyperref, booktabs and Poppler installed. The build extracts both embedded integer tables and compares them with the inputs.

The [frozen Lean declarations](https://github.com/AlexZander-666/boros-moll-interlacing/blob/314bf7b6ee42d8a83c16498866d7ac573d0a31a5/verification/S/Final.lean) and the [verification record](https://github.com/AlexZander-666/boros-moll-interlacing/blob/6af7b5778aef148dcb5a307038499f404c4418ef/evidence/run.json) identify the source and evidence revisions. See also the [build](evidence/build.tsv) and [kernel](evidence/kernel.tsv) indexes.

## Citation and contributions

Bowen Zuo and Xiaojuan Luo (2026). *Strict Interlacing of Consecutive First Turán Transforms of the Boros–Moll Polynomials*. Version 1.0.0. [DOI 10.5281/zenodo.25418251](https://doi.org/10.5281/zenodo.25418251). See [citation metadata](CITATION.cff).

Bowen Zuo discussed proof strategies with GPT and coordinated the research process. Xiaojuan Luo oversaw the overall research direction. Both authors consent to the authorship stated here and each takes responsibility for the entire manuscript. See [AI contributions and scope of review](docs/AI-DISCLOSURE.md).
