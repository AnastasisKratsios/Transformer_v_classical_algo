# Exponential separation in depth and parameter count

The project checks the four supporting results on the interval [0, 1/2], the connected multi-output construction, and the exponential comparison. It uses exact real arithmetic. The core algebra, variation, and network proofs are retained or adapted from the author’s Free_Boolean_Lean project. The specialization, graph construction, work accounting, and comparison extend them.

## Bounds in the abstract

Fix the gate bounds and $\eta>0$. For $L\ge 9$ take $n=2^{2^{L-2}}$, $H=L$, and let $G_L$ denote the minimum cost for uniform coordinatewise relative error $1/20$ in any model satisfying `Comparison.Between`. Here $A=2^\kappa B^2$ and $c=\log(2)/(32\log A)>0$.

$$
P_L=20L-11,\qquad W_L=L(84L-29),\qquad c2^L\le G_L\le L2^L.
$$

The work equality uses the specified sparse scalar schedule. In particular, for $D_L\in\{P_L,W_L\}$,

$$
L-2\log_2 L+\log_2(c/84)
\le \log_2(G_L/D_L)\le L,\qquad
\lim_{L\to\infty}\frac{\log_2(G_L/D_L)}{L}=1,\qquad
\lim_{L\to\infty}\frac{\log_2(G_L/D_L)}{P_L}=\frac1{20}.
$$

The proof permits either denominator at each depth. The normalized work ratio $(G_L/W_L)/2^L$ tends to zero. The finite upper bound for $G_L/W_L$ is $2^L/L$. For one token, the minimum cost is between $c2^{P_L/20}$ and $2\cdot2^{P_L/20}$ and the work lies between $4P_L$ and $5P_L$.

## Reproduce

Use Lean 4.24.0 with the supplied toolchain and Lake manifest. In the extracted directory run

```bash
bash verify.sh --cache
```

This fetches Mathlib dependencies as needed. Run `bash verify.sh` to repeat the check with local dependencies. The recorded verification used the Lean compiler directly with the matching Mathlib v4.24.0 compiled modules on its search path. The archive includes the sources, the pinned manifest and the compiler’s audit output. It omits the toolchain, generated binaries and dependency cache.

`Audit.lean` traverses every imported project declaration of theorem, definition or opaque kind, including private and generated declarations. It rejects any project axiom and any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints individual axiom reports for the main results. The count reported by the audit includes compiler-generated declarations.

## Theorem map

Every declaration below has the prefix `Separation.`.

| Manuscript step | Principal declarations |
| --- | --- |
| Algebraic graph bound | `Dag.Run.erase`, `Mixed.Computes.graph`, `Overview.algebraic` |
| Logarithmic variation, including the change of variables | `Variation.variation`, `Overview.logarithmic_variation` |
| Scalar Swish stack and exact coefficient count | `Stack.one_token_stack`, `Overview.realization` |
| Relative approximation of the stack | `Mixed.transfer`, `Mixed.scaled_power`, `Overview.direct_lower`, `Overview.direct_upper`, `Comparison.bounds` |
| Depth and parameter calibration | `Overview.depth_exact`, `Overview.size_exact` |
| Diagonal restriction and paid-gate lower bound | `Overview.restrict_output`, `Overview.parallel_lower` |
| Sparse evaluation, operation lists and work | `Stack.sparseNetwork_eq`, `Stack.measured_work`, `Stack.work_exact` |
| Connected upper circuit with H sources and H sinks | `Layout.Arithmetic.order`, `Layout.connected_upper`, `Layout.witnessed_subset` |
| Two-sided ratio, asymptotic rate and exponential bounds | `Comparison.ratio`, `Comparison.rate`, `Comparison.exponential_separation` |
| Arbitrary token count and calibrated circuit bounds | `Comparison.token_bounds`, `Comparison.calibrated` |
| Parameter scale, exact schedule and one-token cost | `Comparison.parameter_scale`, `Comparison.schedule_bounds`, `Comparison.abstract_bounds`, `Comparison.one_token_bounds` |
| Cost and ratio rates per coefficient | `Comparison.cost_parameter_rate`, `Comparison.parameter_rate` |
| Two gain bounds and logarithmic limits | `Comparison.size_gain_bounds`, `Comparison.size_gain_rate`, `Comparison.work_gain_rate`, `Comparison.work_gain_div_pow` |
| Abstract with either denominator at each depth | `Comparison.gain_log_bounds`, `Comparison.joint_gain_rate`, `Comparison.joint_gain_parameter_rate` |
| Explicit endpoint models | `Overview.exponential_separation`, `Comparison.connected_separation` |

## What the formalization models

The bivariate polynomial is a finite vector of univariate polynomials, one for each power of the output. The relative-error inequalities hold at every input and every coordinate. They express the uniform norm bound pointwise. The network is the explicit six-coordinate pre-normalized residual stack with zero attention. Its arrays, scalar transformations, and coefficient counts are defined in `Stack.lean`. On H rows it applies the same scalar function independently using one parameter list.

The sparse schedule counts the specified scalar operations. Its work is exactly H(84m + 55) for m Newton blocks and one final block. The dense and sparse network values agree. The operation lists record scalar operation types and lengths. They do not model hardware runtime, bit complexity, or floating-point behavior.

## Circuit models and scope

The proofs use two explicit classes of attainable costs.

* `Overview.costs` is the relaxation used for the lower bound. A run contains a list of input and gate values, ordered injections of parent positions, compatible domains, arbitrary free Boolean tests, and paid gates subject to the algebraic or selection conditions in `Graph.Gate`. The relaxation permits arbitrary output positions and disconnected graphs. Weak connectivity and output pruning are unnecessary for the lower bound. Restriction to the diagonal and the first output preserves the paid-gate bound even when that output is Boolean.
* `Layout.witnessed` supplies connected upper circuits. A binary sum or product has two distinct parent positions, and squaring uses a paid copy. A free predicate reads every core vertex and returns false. A unary constant on this bit supplies 399/400. Each final product reads this shared coefficient and its own unscaled power. Lean verifies acyclicity, weak connectivity, the source and sink descriptions, the error, and cost at most H(7 + 3 floor(log₂ n)). It also proves inclusion of these circuits in the relaxed model.

`Comparison.Between` requires the chosen attainable-cost sets to include the connected witnesses and to be contained in the relaxation. For each such model, Lean proves attainment of the minimum and the explicit cost inequalities. With H = L, n = 2^(2^(L−2)), and L ≥ 9, the bounds on the quotient use the coefficient log(2)/(2688 log(A)), where A = 2^κ B². Lean proves that the normalized base-two logarithm of the quotient tends to one. Both endpoint models are verified instances of the inclusion hypotheses. The general comparison uses the connected upper construction with three gates per binary digit. The preliminary unrestricted construction in `Result.lean` uses a looser bound.

The interpretation of the manuscript’s dictionary as an intermediate model is a mathematical argument in the paper. There is no separate parser or end-to-end identification theorem for every syntactic convention in the LaTeX definitions. In the lower-bound direction the paper orders each finite DAG, keeps the active parent of a projection, and represents its operations by the proved gate rules with B = max(2,k,2r⋆), κ = max(k,3). In the upper-bound direction the connected construction uses only the permitted gates. Lean checks the explicit graph and gate properties used in those arguments. It does not certify the prose, bibliography, numerical experiments, or the equivalence of arbitrary implementations of a Transformer.
