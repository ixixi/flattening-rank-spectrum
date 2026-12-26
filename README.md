# Rank Gaps for Tensors over Finite Fields with All Flattening Ranks at Most Two

[Project repository](https://github.com/ixixi/flattening-rank-spectrum) · [Preprint PDF](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean entry point](FlatteningRankSpectrum.lean) · [Type and axiom checks](checks/Verify.lean)

The Lean 4 formalization accompanies the preprint by [YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784) dated 26 December 2026.

[Hexagon 2612.08196v2](https://hexagonmath.org/abs/2612.08196v2) · [Formalization metadata](formalization.yaml) · Reserved Zenodo DOI `10.5281/zenodo.25648219`

The Lean code, including the 55 companion modules in `vendor/`, and the registration files are licensed under [Apache 2.0](LICENSE). The preprint and its TeX source remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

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

## Comparing the statements with the proofs

The [Challenge](SpectrumReview/Challenge.lean) uses only Mathlib. Its ten deliberate placeholders specify the statements selected by [Comparator](comparator.json). The [Solution](SpectrumReview/Solution.lean) proves them from the [library accompanying the preprint](https://github.com/ixixi/flattening-rank-spectrum/tree/a87ee4e5624993aa1f1b3b09be91eec429190147). The included modules from the [testing project](https://github.com/ixixi/tensor-flattening-tests/tree/3972cabff71fb99757506a4d8bb31e1ac028e601) and the [multiplication project](https://github.com/ixixi/quadratic-multiplication-rank/tree/5385451265ef6b344ec9387c8c4072773b057adb) agree byte for byte with those revisions.

Both ranks in the Challenge are minima over lengths of decompositions. The Solution identifies them with the minima in the library using its proofs that such decompositions exist. Every use of the scalar multiplication rank in the spectrum formulas assumes a quadratic field extension and a nonzero linear functional. The auxiliary convention $R_0=0$ has no effect on those formulas. For positive arities, a basis expansion in the finite-dimensional extension ensures a nonempty set of possible lengths. The results leave later $R_s$ as parameters.

| Paper | Declarations in `SpectrumReview` | What is compared |
|---|---|---|
| Theorem 1.1 | `finite_spectrum`, `active_count` | Prescribed and unrestricted ranks, the maximum and the number of active axes at ranks above $d$ |
| Theorem 1.2 | `interval`, `boundary`, `runner_up` | The interval range, the full and fully active spectra at $q+2$ axes, and the second largest rank beyond the first gap |
| Theorem 1.3 | `gap_iff`, `infinite_spectrum` | The field criterion and both infinite-field spectra for $d\ge1$ |
| Theorem 2.1 | `product_model` | The equivalence with taking the coefficient of $\omega$ in a product in an algebra with $\omega^2=a+b\omega$ |
| Corollary 6.1 | `cut_criteria` | Exact detection by (W) and (T) together, and preservation for at least four prescribed active axes under (W) alone |
| Corollary 6.2 | `uniform_tests` | One logarithmic list of cuts chosen before the field and dimensions |

Condition (T) requires a listed cut separating each specified axis of dimension at least three from any two other axes simultaneously. A prescribed active set can be empty, giving ranks zero and one. A single active axis cannot occur.

On Linux with bubblewrap available, run the following commands in the project root.

```sh
lake build SpectrumReview.Solution
lake comparator
```

## Rebuilding the preprint

To build the paper from its self-contained TeX source, run in `paper/`

```sh
SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 TZ=UTC latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## AI assistance

Yuri Odagiri directed the research and checked and understood parts of the paper. AI generated most of the text. Research notes prepared with ChatGPT (GPT-6.3 Astra) suggested connecting the two companion results. OpenAI Codex (GPT-6.3 Astra) developed the coordinate proof and gap analysis, formalized and checked the results, prepared the manuscript and figure, and assisted with literature checks. Gemini provided manuscript feedback. Only AI agents reviewed the Lean content. The author has not checked the Lean formalization personally.
