# Rank Gaps for Tensors over Finite Fields with All Flattening Ranks at Most Two

[Project repository](https://github.com/ixixi/flattening-rank-spectrum) · [Preprint PDF](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean entry point](FlatteningRankSpectrum.lean) · [Type and axiom checks](checks/Verify.lean)

The Lean 4 formalization accompanies the preprint by [YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784) dated 26 December 2026.

[Version DOI 10.5281/zenodo.25648219](https://doi.org/10.5281/zenodo.25648219) · The preprint and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Over a finite field of order $q$, consider a tensor with $d\ge 2$ axes of dimensions at least two. An axis is active if its singleton flattening has rank at least two. Assume every flattening has matrix rank at most two. Under this assumption every active axis has singleton rank exactly two.

Write $R_s$ for the ordinary rank over the base field of a nonzero linear functional applied to a product of $s$ elements of the quadratic extension.

* For a prescribed set of $s\ge2$ active axes the possible ordinary ranks are exactly $2,s,R_s$.
* With no support restriction the spectrum is $\{0,\ldots,d\}\cup\{R_s:3\le s\le d\}$ and the maximum is $R_d$.
* The spectrum is an interval exactly for $d\le q+1$. At $d=q+2$ the only rank above $d$ is $2q+2$. At $d\ge q+3$ the second largest rank is $R_{d-1}$ and lies at least three below the maximum.

More generally let $d\ge1$, with all dimensions at least two. When $d=1$, every flattening has just one row or one column, so there are no active axes and the ranks are $0,1$. Over any infinite field, including every algebraically closed field, the spectrum is exactly $\{0,\ldots,d\}$. On a prescribed set of $s\ge2$ active axes it is $\{2,s\}$. Theorem 1.3 gives a criterion over arbitrary fields. There is a missing nonnegative integer below an attained rank if and only if the field is finite and $d\ge q+2$.

For instance, in four axes over the field with two elements, rank six occurs and rank five is impossible under the flattening conditions.

A list of cuts satisfies (W) if, for any two disjoint pairs of axes, some listed cut separates the members of both pairs. Over any field, (W) alone preserves the rank spectrum for each prescribed active set $S$ of size $s\ge4$ (Corollary 6.1). The ranks are $2,s$ over an infinite field and $2,s,R_s$ over $\mathbb F_q$. In particular, at $d=q+2$ over $\mathbb F_q$ with all axes active, the ranks are $2,q+2,2q+2$.

For every $d\ge4$, Corollary 6.2 gives one list of $5\lceil\log_2 d\rceil-2$ nonconstant cuts, allowing repetitions, that preserves the full spectrum and each prescribed active set over every field.

## Verification

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Lean installed through elan, run from the project root

```sh
sha256sum -c vendor/SHA256SUMS
lake exe cache get
lake build
lake env lean checks/Verify.lean
```

The source tree includes the required Lean modules from YURI ODAGIRI's companion works [*Testing All Tensor Flattenings for Rank at Most Two with Logarithmically Many Cuts*](https://doi.org/10.5281/zenodo.25648240) ([Hexagon 2612.08203v1](https://hexagonmath.org/2612.08203v1)) and [*Optimal Multiplication Formulas in Field Extensions and Rank Doubling over Finite Fields*](https://doi.org/10.5281/zenodo.25648231) ([Hexagon 2612.08207v1](https://hexagonmath.org/2612.08207v1)). The [source manifest](vendor/SHA256SUMS) pins the transitive imports of `TensorFlatteningTests.Logarithmic`, `TensorFlatteningTests.Quartets` and `QuadraticMultiplication.Doubling`. These are the 26 December 2026 versions of the testing paper (28 modules used) and multiplication paper (27 modules used). No separate checkout of either project is required.

In the `FlatteningRankSpectrum` namespace, [Consequences](FlatteningRankSpectrum/Consequences.lean) contains `model_iff` over arbitrary fields, `boundary` without an extension parameter, `interval_iff`, `runner_up` and the test results `passing_active` and `passing_boundary`. In [Algebra](FlatteningRankSpectrum/Algebra.lean), `plane_model` gives an $F$-linear map intertwining $rI+sH$ with multiplication by $r+s\omega$. [Spectrum](FlatteningRankSpectrum/Spectrum.lean) contains `fixed_axes_iff`, `spectrum` and `maximum`. All results use ordinary rank over the ground field.

[Fields](FlatteningRankSpectrum/Fields.lean) contains `fixed_axes_infinite`, `spectrum_infinite`, `spectrum_algClosed` and `hasGap_iff`. [ShortTests](FlatteningRankSpectrum/ShortTests.lean) contains `all_cuts` and `uniform_tests`.

To build the paper from its self-contained TeX source, run in `paper/`

```sh
SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 TZ=UTC latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## AI assistance

OpenAI Codex (GPT-6.3 Astra) helped develop the coordinate proof and gap analysis, formalize the results, prepare the manuscript and figure, and check the literature and proofs. The paper describes the contributions in its acknowledgments.
