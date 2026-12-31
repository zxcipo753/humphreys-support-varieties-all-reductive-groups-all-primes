# Set-Theoretic Support Varieties for First Frobenius Kernels Across All Connected Reductive Groups and All Primes

**Peiwei Wu and Qian Peng**  
December 28, 2026

[Manuscript PDF](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25703983)

Version `1.0.3` (preserving the original first-release date December 28, 2026) rebuilds `main.pdf` cleanly from the revised LaTeX source (incorporating the earlier `v1.0.2` additions in Sections 10 and 21 together with proof-structure refinements and expository polish while leaving all formal theorem statements and `verify.py` unchanged). The archived Stage-1 Lean 4 companion `humphreys-support-varieties-lean4-stage1-v101.tar.gz` remains pinned to the [v1.0.1](https://zenodo.org/records/25738540) manuscript.

Qian Peng is the sole corresponding author. Contact [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

## The support formula

Let $G$ be a connected reductive group over an algebraically closed field $k$ of characteristic $p>0$. Write $G_1$ for the first Frobenius kernel. For every dominant weight $\lambda$, including singular weights, the paper proves the equality of closed sets

$$
V_{G_1}(T_p(\lambda))=D_k(O_w)
=G_k\cdot\mathfrak g_k(h_{O_w},\ge 2).
$$

The left side is the self-extension support of the indecomposable tilting module. On each simple factor the alcove containing $(\lambda+\rho)/p+\epsilon\rho$ for sufficiently small $\epsilon>0$ selects the ordinary affine two-sided cell of $w$. Its complex nilpotent orbit $O_w$ gives the Dynkin cocharacter used on the right. The grading uses integer torus weights in the target characteristic. The statement concerns points and makes no claim about scheme structure.

The theorem covers **all primes**, including all bad primes. The fourteen exceptional pairs singled out for the small-prime comparison have $p\le h$, where $h$ is the Coxeter number. They include some small good primes.

| Type | Primes in the comparison | Main parts of the argument |
| --- | --- | --- |
| $F_4$ | 2, 3 | Sections 13–17 |
| $E_6$ | 2, 3, 5, 7 | Sections 12–14 and 16–17 |
| $E_7$ | 2, 3, 5, 7 | Sections 11–14 and 16–21 |
| $E_8$ | 2, 3, 5, 7 | Sections 11–14 and 16–21 |

Section 7 treats $G_2$ at every prime. Sections 4, 6, 8, 11 and 20 handle the classical series. Section 9 passes to products, tori and central quotients, including nonsmooth kernels. Sections 12–14 and 16–21 also cover the other exceptional primes.

[Qiyue Tang](https://hexagonmath.org/2611.00364v2) treats $p>h$. The proof builds on the completed coefficient ideals, classical column choices, spherical words, and contact and Fourier models in that work. In particular Section 19 uses the nine source choices and ten target blocks in Tang's Table 3. We recompute the actions and prove the required bounds for the wider ranges of primes. Tang's [scheme-theoretic results](https://hexagonmath.org/2611.00408v2) also concern $p>h$. [Peng and Wu](https://github.com/zxcipo753/type-a-humphreys-support-all-primes) treat type A for all primes.

## Finite tests and tensor generators

For a simply connected simple group let $P^+$ be its dominant weights and $\rho$ the half-sum of the positive roots. Theorem 6 reduces the upper inclusion to the finite set

$$
\Lambda_p=\{\lambda\in P^+\mid p\rho-\lambda\text{ is a nonnegative real combination of simple roots}\}.
$$

There is no root-lattice congruence in this condition. With $H=\langle\rho,2\rho^\vee\rangle$, the length bound is $H+\lfloor H/p\rfloor$ across all faces. The separate fixed-face argument has a bound of $2H$. Section 10 refines both bounds using the distances of the coroot pairings to integers. The program's $B=2H+3|\Phi^+|$ is the initial bound from Section 5.

Corollary 10 gives a bounded tilting factor with exactly the same support for each indecomposable tilting. For any fixed exponent, containment of the corresponding power of the radical in the self-extension annihilator can also be tested on $\Lambda_p$. Corollary 11 extends these tests to general connected reductive groups. If $L$ is the projection of the descending weight lattice to the semisimple part $P$, the new bound there is $p\rho+\gamma$. The fundamental weights in $\gamma$ have no nonempty sublist with sum in $L$, so at most $|P/L|-1$ are needed. Choose a single lift for each eligible weight. The argument does not infer reducedness at small primes.

## Lean 4 companion

The [archived first stage](https://github.com/zxcipo753/humphreys-support-varieties-all-reductive-groups-all-primes/releases/tag/v1.0.1) of the Humphreys companion proves the truncated-polynomial freeness criterion, the primitive tensor product rule and a graded trace obstruction. It proves a saturation criterion for the natural general linear representation. Its bounded tests and upper-tail argument have explicit hypotheses. The companion’s statement concordance in `SCOPE.md` records the remaining steps. The companion does not formalize the general tilting support formula, the cohomological identification or the full cell and orbit geometry.

The archive's source hashes and statement index refer to the published v1.0.1 manuscript and program. The revised finite tests, tensor generators and annihilator argument are proved on paper. The current program additionally checks the prime-seven test counts, the initial spherical supports and the source counts at each vertex, and selects sources separately by Weyl group.

## Reproduce the finite calculations

Run the following command from the directory containing the files. Python 3.9 or later with the standard library suffices. The program reads no data files and makes no network requests. Keep assertions enabled.

```sh
python3 -I -B verify.py
```

A successful run exits with status 0 and ends with `PASS. Finite assertions verified. The mathematical implications are in main.tex.` The exceptional finite certificates are used in the proof. The bounded tests of the general classical formulas are regression checks.

- At $F_4$ in characteristic 3, 112 pairings resolve 110 ambiguous columns. There are 72 corrections and 1,080 diagonal columns.
- For $E_6$, the calculation on 51,840 elements resolves all 17 ordinary two-sided cells.
- The two integral pairings for the last $E_8$ column have absolute values 18 and 9. Section 18 also computes them by hand using eight nonzero terms in total.
- For the odd classical series, 272 recurrence checks and 42,140 prefix checks test the formulas proved in Section 20.

At each vertex in Section 19 the program maximizes only over a certified list of sources. The proof gives $m_{\mathrm{list}}(E)\le m_p(E)\le d(E)$. Equality of the computed upper tails forces both inequalities to be equalities for $d(E)\ge c$. Each required maximum has a listed witness. Differences printed below the cutoff concern only the list and imply no failure of the unrestricted comparison.

| Type | $p$ | Cutoff $c$ | Entries at or above $c$ | Total |
| --- | --- | ---: | ---: | ---: |
| $E_7$ | 2 | 28 | 91 | 352 |
| $E_7$ | 3 | 18 | 175 | 352 |
| $E_7$ | $\ge 5$ | 0 | 352 | 352 |
| $E_8$ | 2 | 56 | 98 | 567 |
| $E_8$ | 3 | 36 | 259 | 567 |
| $E_8$ | $\ge 5$ | 0 | 567 | 567 |

The program uses 5 for the common list valid at every $p\ge 5$. The geometric comparisons, the passage to simple subquotients, and the deductions about support are mathematical arguments in the paper.

## Build and check the files

The checksum manifest covers the five individual files listed in it, including the current PDF. Verify these files before rebuilding. To compile a separate copy of the PDF with Tectonic, run the last two commands. The bibliography is included in the source. Tectonic may download TeX packages on first use.

```sh
shasum -a 256 -c SHA256SUMS.txt
mkdir -p build
tectonic --outdir build main.tex
```

## Citation and repository

[Citation metadata](CITATION.cff) covers the verification software. [Zenodo metadata](.zenodo.json) describes the preprint. The [GitHub repository](https://github.com/zxcipo753/humphreys-support-varieties-all-reductive-groups-all-primes) hosts the paper and its verification software.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
