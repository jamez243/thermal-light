# What finite bands can hide in thermal light

**A finite set of perfect band readings can leave the arithmetic of an entire spectrum undetermined.** For an ideal blackbody mixture with infinitely many temperatures in its support, two arbitrarily small changes in the energy shares can preserve every chosen band reading, total energy and root-mean-square frequency. One choice makes all normalized moments rational. The other makes all except the two fixed moments jointly algebraically independent over the rationals.

[Explore the interactive example](https://jamez243.github.io/thermal-light/) · [Inspect the Lean statement](ThermalLight/ThermalLight/Infinite.lean#L123) · [Join the open review](https://github.com/jamez243/thermal-light/issues/1)

[![The interactive example: two spectra that match in bands A and B but differ in a faint hot peak, with a slider for the hot source](docs/slider.png)](https://jamez243.github.io/thermal-light/#example)

**Research draft · 17 December 2026.** The mathematical statements have been checked locally in Lean 4.34.1. Independent human review is welcome. Priority and applicability to real instruments remain open.

## What the theorem says

A band measures the energy between two frequencies. A moment summarizes the entire spectrum by giving higher frequencies progressively more weight. The normalized moment of order $j$ is $Q_j=\langle\nu^j\rangle/\langle\nu^2\rangle^{j/2}$, where the average uses energy as its weight. Hence $Q_0=Q_2=1$.

Start with a probability measure $\mu$ on positive scaled temperatures with infinite support, all nonnegative integer moments finite and $\int t^2\,d\mu=1$. Choose **any fixed finite family** of bands with $0<a_i<b_i<\infty$ and any tolerance $\varepsilon>0$.

The [infinite-support theorem](ThermalLight/ThermalLight/Infinite.lean#L123) gives two bounded continuous reweightings $w$ with $w(t)>0$ and $|w(t)-1|<\varepsilon$ everywhere. Both preserve the two normalizations and the integrated energy in each chosen band exactly.

- In one spectrum, every $Q_j$ is rational.
- In the other, no nonzero polynomial with rational coefficients vanishes on any finite tuple of moments at distinct orders drawn from $1,3,4,5,\ldots$.

The [pointwise error bound](ThermalLight/ThermalLight/Infinite.lean#L170) holds at **every positive frequency**. The weights may depend on the family of bands. A new measurement outside that family could distinguish the two models. Neither existence proof needs the odd-zeta independence result.

## A numerical example you can change

The [slider](https://jamez243.github.io/thermal-light/#example) adds a hot source to six ideal blackbodies and adjusts four of the original energy shares. At one part per million of total energy, the extra source changes the normalized fourth moment by a factor of approximately **52.91**. Total energy, RMS frequency and both band integrals stay fixed in the model.

| Quantity | Original | Adjusted |
|---|---:|---:|
| Energy in band A | 42.2986% | 42.2986% |
| Energy in band B | 16.4986% | 16.4986% |
| Fourth normalized moment | 4.246 | 224.622 |

This finite simulation illustrates the danger of inferring a whole spectrum from a few readings. The infinite theorem is a separate exact statement. The simulation uses ideal sources and synthetic data. It says nothing about the presence of such a source in a particular observation.

## Two complementary finite results

For $K$ temperatures, at most $2K-2$ positive odd orders can have algebraic normalized moments. Once that number is reached, all remaining odd moments are jointly algebraically independent. For any choice of $2K-2$ such orders, some positive blend with distinct temperatures makes them rational. The orders are freely chosen. The rational values are selected locally.

[Upper bound](ThermalLight/ThermalLight/Finite.lean#L215) · [Attainability](ThermalLight/ThermalLight/Attain.lean#L206) · [Equality case](ThermalLight/ThermalLight.lean#L26) · [Related work and limitations](PRIOR-WORK.md)

## Reproduce the checks

1. Open [the displayed statements](ThermalLight/checks/statements.txt) and compare the definitions to [the illustrated research note](docs/Thermal-light.pdf). The PDF is the original December 16 draft. Its last-page verification status predates the December 17 Lean checks.
2. Follow the [Lean build and replay instructions](ThermalLight/README.md) from the `ThermalLight` directory. The [local replay](ThermalLight/checks/local-replay.txt) checks the project modules against their imports. For the finite upper bound and its consequences, the [combined audit](ThermalLight/checks/combined-replay.txt) also checks the external odd-zeta proof and supplies it to the conditional statements. The large upstream export is a separate download.
3. To reproduce the numerical example, run `python -m pip install mpmath==1.3.0` in a Python 3 environment and then `python verify.py` from the repository root. The script uses quadrature and interval bounds. To use the slider offline, open [docs/index.html](docs/index.html) in a browser after downloading the repository.

Lean checks the stated mathematics using the closed normalized moment formula as a starting point. Deriving that formula from the full Planck spectrum and validating an instrument model are outside the formal checks.

## AI use and review

The human contributor asked the research questions, directed the investigation, requested formal verification and chose to share the work for scrutiny. OpenAI's ChatGPT and Codex proposed the mathematical claims, developed the arguments, wrote the Lean proofs and numerical checks, ran the local verification, searched for prior work, and drafted the text and interactive illustration. The author of the underlying odd-zeta result is credited separately in the [verification notes](ThermalLight/README.md). Tool output and literature comparisons may contain errors.

**Mathematicians, astrophysicists and Lean users are invited to [challenge the result here](https://github.com/jamez243/thermal-light/issues/1).** A citation to a stronger theorem, a mismatch between a mathematical definition and an observable, or a reproducible counterexample would be especially useful.
