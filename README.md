# Heterogeneous CES Fisher Supply-Shock Welfare Bands

Take at least two buyers and two divisible goods. Budgets, supplies and all utility weights are strictly positive. Each buyer has a CES elasticity strictly between zero and one. The library proves existence, uniqueness and smooth dependence of the clearing price on supply. At equilibrium the row of log welfare derivatives for each buyer sums to one. Every proper nonempty leading sum after decreasing rearrangement is strictly below the corresponding cascade sum.

To form the cascade for buyer i, sort the other buyers' ratios (1 − σ)/σ in decreasing order. Start with one and multiply successively by the negatives of the first min(n,m) − 1 ratios. Append zeros through index m, numbering from zero. Subtract each level from the preceding one and sort the resulting m differences in decreasing order. These weights give the sharp lower and upper welfare ratios when applied as exponents to the positive supply multipliers in increasing and decreasing order, respectively. Both inequalities are strict for nonconstant multipliers. A constant multiplier scales welfare by that same factor.

For profiles in a fixed closed subinterval of (0,1), a positive uniform lower bound and finite uniform upper bound hold for increases by a fixed g > 1 on exactly q goods, with q ≥ 1 fixed and m > q, precisely when the interval starts at or above one half. For all nonempty proper subsets at fixed g > 1, or all shocks in a fixed positive box with distinct endpoints, the interval must start strictly above one half, and this suffices. The library also gives the corresponding leading-product and sum tests for successive prefixes of one infinite elasticity profile.

## Building and reading the proofs

Lean and Mathlib are pinned to v4.35.0. With Mathlib available, run

```sh
lake build
lake build HeterogeneousMajorizationSupplyShockWelfareBands.Verify
```

The six statements listed in `comparator.json` appear in `Challenge.lean` with specification placeholders. `Solution.lean` imports the proved library. The namespace is `CESFisher`. The library uses no external theorem hypotheses. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The verification module prints the axioms of each declaration explicitly listed there.

| Module | Result |
| --- | --- |
| Foundations | Demand, equilibrium and the defining derivatives |
| Main | Strict majorization, independence, sharp nonconstant bands and stability criteria |
| Attainment | Simultaneous row limit and exact supremum of the row norm |
| Scaling | Uniform multiplier identity |
| Sharp | Joint approximation of each endpoint and the sorted row |
| Families | Exact bands for fixed cardinality, arbitrary nonempty proper subsets and positive boxes |

See [the proof guide](sources/lean-proof.md) for the correspondence with the written arguments. The older written proof in `sources/proof.md` has its own numbering. Its Proposition 4.1 corresponds to the market application of the more general signed induction in Proposition 14 of the paper. Its Corollary 7.1 corresponds to Corollary 7 of the paper. [The mathematical statements](sources/target.md) give the notation.

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Copyright (c) 2026 Tyler B. Hughes. Released under the Apache License 2.0.

## Prior Work and Antecedents

The library assumes none of these results.

- **Noa Avigdor-Elgrabli, Yuval Rabani, and Gala Yadgar**, *"Convergence of Tâtonnement in Fisher Markets"* (`arXiv:1401.6637`). The nearest source. It displays the Hessian of the dual objective function for nested utilities with one common CES parameter. The same calculation gives it for different parameters. The row sum, uniform scaling, the bounds for min(n,m) = 2, stability for a fixed number of shocked goods if all elasticities are at least one half, and stability for all proper subsets and for bounded shocks if they are at least some number above one half, can be derived from this version with extra arguments, which the paper does not give. The written proof makes the calculation for different parameters, one for each buyer, and CES utilities without nesting. The library does not state the Hessian. In a positive market with elasticities in (0,1), `dual_deriv` and `aggregate_deriv` give the first derivatives of the dual objective function and of aggregate demand at positive prices, and `market_foundations` uses both.
- **Yun Kuen Cheung, Martin Hoefer, and Paresh Nakhe**, *"Tracing Equilibrium in Dynamic Markets via Distributed Adaptation"* (`arXiv:1804.08017`). Price adjustment when supplies, budgets and utilities change over time. A remark in Section 3 states as well known that all prices rise by the factor 1/c if all supplies are multiplied by c < 1. The library proves this step itself and derives `uniform_scaling` from it.
- **Jordan J. Norris** (2025), *"Bounding High Dimensional Comparative Statics"*, working paper (`https://www.qmul.ac.uk/sef/media/econ/events/Bounding-High-Dimensional-Comparative-Statics_compressed.pdf`). Sharp bounds under diagonal dominance, which gives size-independent bounds if all elasticities have a common lower bound strictly above one half. For profiles in a fixed closed subinterval of (0,1) that starts strictly above one half, the library proves such bounds on the welfare ratio by another argument, from the cascade sums. They cover increases by a fixed factor above one on arbitrary nonempty proper subsets of the goods, and shocks in a fixed positive box with distinct endpoints.
- **Treb Allen, Costas Arkolakis, and Xiangliang Li** (2024), *"On the Equilibrium Properties of Spatial Models"*, American Economic Review: Insights (`doi:10.1257/aeri.20230495`). Uniqueness by a spectral radius. The version of January 2024 was read (`https://arkolakis.com/wp-content/uploads/AAL-Equilibrium-Networks.pdf`).
- **Mark Bamba** (2025), *"Comparative-Static Heuristics in Spatial Models"*, working paper (`https://markbamba.github.io/files/Heuristics.pdf`). Direct and indirect effects in spatial models.
- **Edmund Eisenberg** (1961), *"Aggregation of Utility Functions"* (`doi:10.1287/mnsc.7.4.337`). Uniqueness of equilibrium satisfactions for homogeneous utilities under the usual regularity conditions. Only the abstract was read. The library proves existence and uniqueness of the clearing prices directly.
- **Kamal Jain and Vijay V. Vazirani** (2010), *"Eisenberg-Gale markets: Algorithms and game-theoretic properties"* (`doi:10.1016/j.geb.2008.11.011`). The class of markets to which these belong. Only the abstract was read.
- **Herve Moulin and William Thomson** (1987), *"Can Everyone Benefit from Growth? Three Difficulties"*, Rochester Center for Economic Research, Working Paper 87 (`https://www.sas.rochester.edu/eco/rcer/papers/rcer_87.pdf`). For some convex homothetic preferences, Pareto optimality, resource monotonicity and individual rationality from equal division are incompatible.
- **Herve Moulin and William Thomson** (1988), *"Can everyone benefit from growth? Two difficulties"* (`doi:10.1016/0304-4068(88)90016-X`). The article version. Only the abstract was read.
- **Herve Moulin** (1987), *"Common Property Resources: Can Everyone Benefit from Growth?"*, conference paper (`https://hdl.handle.net/10535/5752`). Examples in which an agent loses when resources grow.
- **Christopher P. Chambers and Takashi Hayashi** (2020), *"Can everyone benefit from innovation?"* (`doi:10.1016/j.jmateco.2020.02.001`). Impossibility results on technical progress. Only the abstract was read.
- **Robert J. Aumann and Bezalel Peleg** (1974), *"A note on Gale's example"* (`doi:10.1016/0304-4068(74)90012-3`). A trader gains by discarding a part of the own endowment.
- **Anna Bogomolnaia, Herve Moulin, Fedor Sandomirskiy, and Elena Yanovskaya**, *"Dividing goods or bads under additive utilities"* (`arXiv:1608.01540`). If common goods are divided by the competitive rule under additive utilities, no agent loses when the goods grow.
- **Kristian Behrens, Sergei Kichko, and Philip Ushchev** (2026), *"Intersectoral demand linkages: Good shocks, bad outcomes?"* (`doi:10.1016/j.jinteco.2026.104226`). Sectoral shocks with monopolistic competition. Only the abstract was read.
- **Yun Kuen Cheung, Richard Cole, and Ashish Rastogi**, *"Tatonnement in Ongoing Markets of Complementary Goods"* (`arXiv:1211.2268`). Convergence of price adjustment for CES utilities with elasticity above one half and at most one.
- **Yun Kuen Cheung, Richard Cole, and Yixin Tao**, *"Dynamics of Distributed Updating in Fisher Markets"* (`arXiv:1806.04746`). Rates of convergence of damped proportional response for CES utilities, linear if no buyer has a linear or Leontief utility.
- **Alexis Akira Toda and Kieran James Walsh**, *"Recent Advances on Uniqueness of Competitive Equilibrium"* (`arXiv:2402.00998`). Survey, and the source for a result of Chipman with the threshold one half.
- **Zhigang Cao and Sijie Wang**, *"Hilbert Elasticity"* (`arXiv:2612.40982`). A condition for uniqueness and convergence in CES exchange economies.
- **Christopher J. Hillar, Shaowei Lin, and Andre Wibisono**, *"Inverses of symmetric, diagonally dominant positive matrices and applications"* (`arXiv:1203.6812`). It quotes the classical bound of Varah (1975) for the inverse of a strictly diagonally dominant matrix and sharpens it for symmetric matrices with positive entries bounded below. The classical bound gives another route to bounds that do not depend on the size of the market if all elasticities are at least some number above one half. For profiles in a fixed closed subinterval of (0,1) that starts strictly above one half, the library proves such bounds on the welfare ratio by another argument, from the cascade sums. They cover increases by a fixed factor above one on arbitrary nonempty proper subsets of the goods, and shocks in a fixed positive box with distinct endpoints.
- **Denizalp Goktas, Jiayi Zhao, and Amy Greenwald**, *"Tâtonnement in Homothetic Fisher Markets"* (`arXiv:2306.04890`). Convergence of price adjustment, described by the elasticity of the Hicksian demand.
- **Yixin Tao and Weiqiang Zheng**, *"Fisher Meets Lindahl: A Unified Duality Framework for Market Equilibrium"* (`arXiv:2511.04572`). It extends proportional response dynamics to markets with total complements utilities. Only the abstract was read.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
