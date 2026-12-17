# Thermal light in Lean

This is a local Lean 4 project for the finite-mixture and infinite-support results in *What finite bands can hide in thermal light*. It is a research artifact. The checks establish the stated mathematical implications, without assessing scientific priority or the accuracy of an instrument.

## Results

Take positive energy fractions \(w_i\) and positive scaled temperatures \(t_i\), with \(\sum w_i=\sum w_i t_i^2=1\). There are \(K=n+1\) components. The formal model starts from the closed formula for the dimensionless energy-weighted moment

\[
Q_j = \frac{15(j+3)!\,(\sqrt{21/40})^j\,\zeta(j+4)}{\pi^{j+4}}
\sum_{i=1}^{K}w_i t_i^j .
\]

This simplifies the normalization in the paper using \(\zeta(4)=\pi^4/90\) and \(C_2=40\pi^2/21\). The finite proofs use complex numbers to match Mathlib's zeta function. The infinite proofs use the equivalent real series. The temperatures and weights are real. Equality of temperatures is allowed, so the bound applies in particular to distinct temperatures.

| Claim | Lean location | Uses odd-zeta independence |
|---|---|---|
| Any finite set of algebraic odd moments has size at most \(2K-2\). | [Finite.lean](ThermalLight/Finite.lean), `finite_odd_bound` | Yes |
| At least \(m-2K+2\) values among \(m\) selected odd orders are algebraically independent whenever that bound is positive. | [Rank.lean](ThermalLight/Rank.lean), `independent_subset` | Yes |
| Any \(2K-2\) chosen positive odd orders can simultaneously have rational values at distinct temperatures. | [Attain.lean](ThermalLight/Attain.lean), `attainability` | No |
| When \(2K-2\) positive odd moments are algebraic, all remaining odd moments are jointly algebraically independent over \(\mathbb Q\). The rational construction reaches this limit. | [ThermalLight.lean](ThermalLight.lean), `saturation` and `sharp_selection` | Yes |
| For an infinite-support distribution, two arbitrarily small positive reweightings preserve every chosen band exactly. All moments can be rational, or all except \(Q_0,Q_2\) can be jointly algebraically independent over \(\mathbb Q\). | [Infinite.lean](ThermalLight/Infinite.lean), `infinite_support` | No |
| Each reweighted spectrum stays within the same relative tolerance at every positive frequency. | [Infinite.lean](ThermalLight/Infinite.lean), `spectrum_close` | No |
| In a two-component mixture with algebraic \(Q_1,Q_3\), the fifth moment is transcendental. | [Finite.lean](ThermalLight/Finite.lean), `two_source_fifth` | Yes |
| A positive two-component blend exists with \(Q_1=4/5\) and \(Q_3=2\). | [Physical.lean](ThermalLight/Physical.lean), `exact_pair` | No |
| That exact pair can be achieved with a transcendental \(Q_5\). | [ThermalLight.lean](ThermalLight.lean), `sharp_pair` | Yes |
| The fourth moment determines relative variance in squared temperatures and gives a lower bound on temperature range. | [Physical.lean](ThermalLight/Physical.lean), `fourth_moment`, `spread_eq` and `range_lower_bound` | No |
| Positive weights can hide an arbitrarily hot source while preserving a finite response vector, given a right inverse and the growth bound on the response. | [Hidden.lean](ThermalLight/Hidden.lean), `hidden_hot_source` | No |

The positive odd order indexed by \(k\) is \(2k+1\). Each finite bound quantifies over **every** finite selection. The hypothesis on algebraicity includes rational values. The proof counts \(\pi\) once on both sides, and uses the rank of Mathlib's algebraic independence matroid. The two-source example bounds the real zeta series between \(1\) and \(9/8\) at arguments 5 and 7 using a telescoping majorant. Rounded measurements play no role in these proofs.

The hot-source lemma covers energy, the second raw moment and bounded band fractions by including them as rows of a matrix. It uses \(\eta=(B+1)/R^3\) to make \(\eta R^j>B\) for all \(j\ge3\). The assumed matrix right inverse permits an exact correction to all measured readings while leaving the old weights positive. It does not assert that every instrument has a right inverse.

## What the two existence proofs establish

**Finite mixtures, page 3.** Choose the orders first. For example, with \(K=3\), one may choose orders \(1,5,9,17\). Lean proves that some positive blend at three distinct temperatures has rational values at those four orders. The proof chooses the values locally. It gives no guarantee for a prescribed list of rational targets.

[Attain.lean](ThermalLight/Attain.lean) adds orders \(0,2\) to the chosen set. A failure of full rank would produce a nonzero polynomial with at most \(2K\) terms and \(K\) distinct positive double roots. Descartes' rule of signs excludes this. The inverse function theorem gives room to fix the two normalizations and choose rational values for the other coordinates. The [rank bound](ThermalLight/Rank.lean) then gives joint independence at all remaining odd orders using the odd-zeta proof. The argument also excludes repetitions among those remaining values.

**Infinite support, page 4.** Let \(\mu\) be a probability measure on \(t>0\) with infinite support, \(\int t^2\,d\mu=1\), and all nonnegative integer moments finite. Fix any finite family of bands \(0<a_i<b_i<\infty\), and any \(\varepsilon>0\). Each new measure has the form \(w\,d\mu\), with \(w\) bounded and continuous, \(w(t)>0\) and \(|w(t)-1|<\varepsilon\) for every \(t>0\). Both measures preserve \(Q_0=Q_2=1\) and each baseline band integral

\[
\frac{15}{\pi^4}\int_{t>0}\left(\int_{a_i/t}^{b_i/t}
\frac{u^3}{e^u-1}\,du\right)w(t)\,d\mu(t).
\]

The same two weights work for the entire countable list of moments. One makes every \(Q_j\) rational. For the other, no nonzero polynomial with rational coefficients vanishes on any finite tuple with distinct orders from \(1,3,4,5,\ldots\). The weights may depend on the finite family of bands and the tolerance. This does not assert equality for all possible bands at once.

- [Band.lean](ThermalLight/Band.lean) gives the kernel integral and derivative. [Zeros.lean](ThermalLight/Zeros.lean) uses inverse temperature, Rolle's theorem and decay to separate the next power from the bands and earlier powers.
- [Response.lean](ThermalLight/Response.lean) constructs a bounded continuous change of density preserving the previous integrals. [Interpolation.lean](ThermalLight/Interpolation.lean) takes a uniformly converging sequence of changes. Each chosen moment becomes exactly constant after its step.
- [Infinite.lean](ThermalLight/Infinite.lean) applies this procedure to the normalized moments. It verifies the constants at orders \(0,2\), relates the real series to the complex zeta expression, and proves \(|I_w(x)-I_1(x)|<\varepsilon I_1(x)\) for every \(x>0\), with \(I_w\) defined by integrating the positive Planck density.

## Run locally

On the original Windows computer, open PowerShell 7 in this directory and run

```powershell
pwsh -NoProfile -File .\Verify.ps1
```

The script uses the portable Lean installation in `%LOCALAPPDATA%\ThermalLean` when present. It restores the initial working directory and environment after the check. The first run on a new computer needs the dependencies described below. A complete replay can take several minutes and multiple gigabytes of memory.

For a faster check using only Mathlib, run `pwsh -NoProfile -File .\Verify.ps1 -CoreOnly`. The six statements using odd-zeta independence retain an explicit hypothesis in this mode. Both existence results and the spectrum bound are fully proved in this mode. Inspect [the formal statements printed by Lean](checks/statements.txt), [the recorded build](checks/build.txt), [local module replay](checks/local-replay.txt), and [combined kernel replay](checks/combined-replay.txt).

The saved logs separate the local module replay from the combined audit. [Core-only output](checks/core-only.txt) records a build without the external export. The [checksums](checks/SHA256SUMS) cover the sources, configuration, and logs. To print the exact statements locally, run `lake env lean Audit/Statements.lean` after building.

## Reproducing on a fresh computer

Use a short extraction path, Git and [Lean via elan](https://lean-lang.org/install/). The project pins Lean 4.34.1 and [Mathlib commit d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Start from the included Lake manifest. These shell commands run from the project root.

```sh
lake exe cache get
lake build ThermalLight checkThermal
lake env leanchecker --verbose ThermalLight
```

For the full result, download the [MIT-hosted HoffmanBasis solution export](https://math.mit.edu/~drew/leopoldt/exports/HoffmanBasis.solution.ndjson.zst). Decompress it with Zstandard. The archive and Mathlib dependencies are omitted from the source package. Check the uncompressed file against the [published verification table](https://math.mit.edu/~drew/leopoldt/).

```text
SHA-256   236a8e5180c6fa38b38317886a1c978452aa1b8070dbc82e481d38b6dbb01ac6
Bytes     1436135568
```

In PowerShell, use `pwsh -NoProfile -File .\Verify.ps1 -ProofFile /path/to/HoffmanBasis.solution.ndjson`. On systems with the Zstandard CLI and sha256sum, the equivalent final steps are

```sh
zstd -d HoffmanBasis.solution.ndjson.zst
echo '236a8e5180c6fa38b38317886a1c978452aa1b8070dbc82e481d38b6dbb01ac6  HoffmanBasis.solution.ndjson' | sha256sum -c -
lake env ./.lake/build/bin/checkThermal HoffmanBasis.solution.ndjson
```

## What the checker does

1. The normal build checks the thermal proofs with `OddZetaIndependence` defined as a proposition. Statements that need it take a proof argument. The build prints dependencies on axioms. The absence of a new axiom alone does not discharge a theorem hypothesis.
2. Lean's `leanchecker` replays the local mathematical modules against their imports. This is an additional check using the same Lean kernel.
3. [Audit/Main.lean](Audit/Main.lean) reads the solution as data. It keeps matching local names from the compiled environment, rejects new axioms, and invokes [Lean's kernel replay](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Replay.lean) on new declarations. A mismatch that invalidates an application causes failure. This workflow uses the pinned Mathlib imports as its base.
4. The checker supplies [the published theorem](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean) `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta` to discharge each remaining odd-zeta premise. It asks the kernel to accept each resulting theorem with that premise removed, then traverses dependencies of types and proof values. It rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`.
5. Names prefixed `verified_` in the combined log exist in the in-memory audit environment. The ordinary library retains the explicit hypothesis so the base project can be built separately. Re-run the audit to reconstruct the complete proofs.

The [export parser](Audit/Parse.lean) is the unchanged [Lean 4.36.0 parser](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Parse.lean), compiled with Lean 4.34.1. Its original copyright and [Apache 2.0 license](Audit/LICENSE) are included. The export records Lean commit `5045d0056413266e57c625dcd7c365b10e377c52`.

## Boundaries

The project uses the closed moment formula as its starting point. Lean checks the specified band integrals and pointwise spectrum bound. Deriving the closed moment formula from an integral over the full frequency axis, validating physical detector models and establishing priority are separate tasks. The mathematical proofs and local audit driver were prepared with AI assistance. Human peer review is still needed.
