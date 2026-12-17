# Prior work on the three thermal-light theorems

**Search date** 17 December 2026  
**Compared with** [Research note, pages 3–4](docs/Thermal-light.pdf) · [Lean statements](ThermalLight/checks/statements.txt) · [Verification log](ThermalLight/checks/combined-replay.txt)

I found no earlier source stating the three exact normalized blackbody results, either together or separately. This search does not establish priority. The infinite-support result has the strongest case for a distinct contribution. The finite bound is a specific application of a known counting principle. The existence part of the finite result follows quickly from established quadrature theory.

## 1. Finite upper bound and equality

For a blend of \(K\) positive temperatures, at most \(2K-2\) positive odd orders can have algebraic normalized moments. If that many are algebraic, the remaining odd moments are jointly algebraically independent over \(\mathbb Q\). See [the upper bound](ThermalLight/ThermalLight/Finite.lean#L215) and [the equality case](ThermalLight/ThermalLight.lean#L26).

**Closest precedent.** A [public Lean commit dated 13 December 2026](https://github.com/Zhen-WushuiLingchun/arithmetic-tensor-geometry-physics/commit/955ee396184cc883693a63cc5c57ce97180ff876fa1ed95c2cd1e4afbde455ce) in the arithmetic-tensor-geometry-physics repository already contains a general [parameter count and equality case](https://github.com/Zhen-WushuiLingchun/arithmetic-tensor-geometry-physics/blob/main/lean/ATGNotes/Parameters.lean#L19-L56). Its [moment theorems](https://github.com/Zhen-WushuiLingchun/arithmetic-tensor-geometry-physics/blob/main/lean/ATGNotes/Moments.lean#L30-L72) and [odd-zeta interface](https://github.com/Zhen-WushuiLingchun/arithmetic-tensor-geometry-physics/blob/main/lean/ATGNotes/ZetaInterface.lean#L56-L73) treat a related inverse problem. The [14 December draft](https://github.com/Zhen-WushuiLingchun/arithmetic-tensor-geometry-physics/blob/main/docs/claude-deep/string-moments-review-2026-12-14.md) asks how many spectral lines it takes to reproduce prescribed odd zeta values as moments. The dates are from the commit record and the document. They cannot certify the first date of public access.

The overlap is substantial. The general theorem bounds the size of an algebraically independent family recoverable from a parameter list. For blackbodies, total energy and the second moment determine the last weight and the square of the last temperature. For an algebraic \(Q_j\), its nonzero temperature factor allows recovery of \(\zeta(j+4)\) algebraically from those parameters and \(\pi\). Counting \(\pi\) on both sides leaves \(2K-2\). The earlier sources above do not state the resulting bound for arbitrary selected blackbody orders or joint independence of all remaining odd moments.

The independence input itself is due to the upstream work documented in [Andrew Sutherland's verification record, HoffmanBasis section](https://math.mit.edu/~drew/leopoldt/). The local project replays it for the upper bound. The two existence arguments below do not use it.

## 2. Attaining the bound at any chosen odd orders

[The finite existence theorem](ThermalLight/ThermalLight/Attain.lean#L206) lets the user choose the orders. It supplies some rational values at those orders. It does not allow arbitrary prescribed rational targets.

**Closest precedent.** Karlin and Studden's 1966 theory of Chebyshev systems gives interior moment representations by positive nodes and weights. See [Huybrechs, §2, Theorems 2.1 and 2.3 and equation (12)](https://arxiv.org/pdf/1710.11244#page=5). A particularly close match is [Wang and Xu, 2023 preprint, Theorem 5.1](https://arxiv.org/pdf/2310.13534#page=12), which proves the relevant Jacobian is nonsingular at distinct interior nodes with positive weights.

Here is my deduction from Wang and Xu. Take the power exponents \(0,2\) and the chosen \(2K-2\) odd orders. Use their unweighted case, \(\beta=0\), with \(N=K-1\). For distinct integer powers their basis is an invertible change of basis on the same span. A common rescaling puts all temperatures in \((0,1)\) and multiplies the moment coordinates by nonzero factors, preserving rank. The inverse function theorem therefore gives an open set of moment vectors near a positive normalized blend. Fix coordinates \(0,2\) at one, multiply the other coordinates by the nonzero thermal constants, and use density of rational tuples. This yields the stated existence result. I did not find their paper drawing that arithmetic conclusion.

## 3. Infinite support with exactly preserved bands

[The infinite theorem](ThermalLight/ThermalLight/Infinite.lean#L123) starts with any probability measure on positive temperatures with infinite support, all integer moments finite, and mean square one. Given any fixed finite family of positive finite frequency bands and any positive tolerance, two bounded continuous positive reweightings preserve every chosen band integral and both normalizations. One makes all normalized moments rational. The other makes the orders \(1,3,4,5,\ldots\) jointly algebraically independent over \(\mathbb Q\). [The spectrum bound](ThermalLight/ThermalLight/Infinite.lean#L170) applies at every positive frequency. The reweightings may depend on the chosen finite family.

**Closest precedents.** [Winkler (1988)](https://pubsonline.informs.org/doi/abs/10.1287/moor.13.4.581) and [Pinelis (2016)](https://digitalcommons.mtu.edu/michigantech-p/4651/) study measures satisfying finitely many integral constraints. [Lin's survey, §4](https://arxiv.org/pdf/1703.01027#page=13) describes bounded relative perturbations preserving all power moments for certain moment-indeterminate distributions. [Sun and Jaggard (1987)](https://scispace.com/papers/the-inverse-blackbody-radiation-problem-a-regularization-4fum0x7502) study reconstructing a temperature distribution from a spectrum. These results address different parts of the problem.

The strongest distinction is the combination of exact band preservation with arithmetic control of the entire remaining countable sequence, for **every** starting distribution satisfying the hypotheses. The [band separation argument](ThermalLight/ThermalLight/Zeros.lean) prevents any finite collection of those readings and earlier powers from forcing the next moment. The [convergence argument](ThermalLight/ThermalLight/Interpolation.lean) fixes each moment permanently at a finite step. A mere limit of rational approximations would not suffice.

## Shared background and search limits

[Kelley and Bremer (1975)](https://opg.optica.org/josa/abstract.cfm?uri=josa-65-5-559) use frequency moments to recover unresolved blackbodies. [Barenboim and colleagues, equations (4)–(7)](https://arxiv.org/pdf/2512.15893#page=3) give the temperature transform and its gamma-zeta moment formula. [Krause (2026)](https://scispace.com/papers/blackbody-constants-from-g-s-z-s-moments-as-euler-products-a-wa6svmj33upe) studies integrated blackbody constants and the arithmetic of spectral peaks. The peak results concern a different observable. Public Lean work also covers [Planck's law](https://github.com/leanprover-community/physlib/blob/master/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean) and [Planck kernel integrals](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/PlanckDistribution.lean).

I searched web and arXiv indexes, SciSpace, and public GitHub code and commit records. Search terms included blackbody spectral moments, algebraic independence of odd zeta values, rational moments, inverse blackbody radiation, generalized Gaussian quadrature, Müntz systems, moment-set perturbations, and string spectral moments. I checked theorem statements or code for the closest mathematical overlaps. Some publication comparisons relied on abstracts, including Kelley–Bremer and Krause. The scholarly index had intermittent failures, so I also searched arXiv and the web directly.

This was a targeted search. It can miss private manuscripts, recent unindexed material, other languages and equivalent theorems stated in different terms. The date on a private file or a Lean build does not establish a public disclosure date. The search preceded the release of this repository.

**Defensible wording for a manuscript**

We obtain a sharp arithmetic bound for normalized odd moments of finite blackbody mixtures. Attainability follows from classical moment theory. For an infinite-support temperature distribution, we prove that any fixed finite family of exact band measurements permits arbitrarily small positive reweightings with opposite arithmetic behavior across the full sequence of normalized moments. We have found no prior statement of this latter result under these hypotheses.
