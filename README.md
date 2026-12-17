# Transformer Blocks Save Operations via Exponentials and Parameters via Weight Sharing Over Classical Circuits

Lean 4 formalization of the mathematical results in Appendices A–E. The files use exact real arithmetic except where the proposition specifies a dyadic grid. All names below have the prefix `Separation.`.

## Reproduce the verification

Install Lean through [elan](https://github.com/leanprover/elan) and use a shell with Git and Bash. From the directory containing `lean-toolchain`, run

```bash
bash verify.sh --cache
```

The first run requires network access to the pinned dependencies and the mathlib cache. Subsequent checks can use `bash verify.sh`. The two verification commands are

```bash
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.24.0. The manifest pins mathlib to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and records its transitive dependencies. Keep the manifest when copying this repository. The build products and the dependency cache are excluded.

`Audit.lean` traverses the dependencies of every imported project theorem, definition and opaque declaration, including private and generated declarations. It rejects any project axiom and any dependency outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the dependencies of the main theorems. The [reference log](verification/build.txt) records a build from fresh project sources with cached dependencies. The declaration count includes compiler-generated statements.

## Theorem map

| Result | Lean declarations | Source |
| --- | --- | --- |
| Polynomial relation for an entire circuit or a tree | `Graph.graph`, `Graph.Tree.graph` | [Graph](Separation/Graph.lean) |
| Logarithmic variation | `Variation.variation` | [Variation](Separation/Variation.lean) |
| Three power lower bounds | `Power.rare_lower`, `Power.fixed_lower`, `Power.absolute_lower`, `Bounds.power_growth` | [Power](Separation/Power.lean), [Bounds](Separation/Bounds.lean) |
| Exact binary powering | `Arithmetic.binary_powering`, `Bounds.power_upper` | [Arithmetic](Separation/Arithmetic.lean), [Bounds](Separation/Bounds.lean) |
| One two-token block, both errors, 11 coefficients | `Head.two_token_power` | [Head](Separation/Head.lean) |
| One-token stack, depth, relative error, coefficient count and size | `Stack.one_token_stack`, `Stack.block_count_bound` | [Stack](Separation/Stack.lean) |
| Two-unit Swish comparison in the Discussion | `Swish.two_unit_power` | [Swish](Separation/Swish.lean) |
| Exponential sample determinant and its perturbation | `Posterior.monomial_det`, `Posterior.sample_det_lower`, `Posterior.posterior_det_upper` | [Posterior](Separation/Posterior.lean) |
| Posterior lower bound, impossibility of exact evaluation and 9-coefficient block | `Posterior.posterior_omega`, `Posterior.posterior_not_exact`, `Posterior.posterior_tree_not_exact`, `Posterior.two_token_posterior` | [Posterior](Separation/Posterior.lean) |
| Mean-shift lower bounds | `Shift.program_lower`, `Shift.free_recover`, `Shift.tied_recover` | [Shift](Separation/Shift.lean), [Free](Separation/Free.lean), [Tied](Separation/Tied.lean) |
| Both exact minima, lift and 7 coefficients | `Shift.exact_mean_shift` | [ShiftExact](Separation/ShiftExact.lean), [ShiftUpper](Separation/ShiftUpper.lean), [Lift](Separation/Lift.lean) |
| Cost of the specified dense evaluation | `Shift.dense_realization`, `Shift.DenseEvaluation.total_cost` | [ShiftExact](Separation/ShiftExact.lean) |
| Bernoulli mean on the grid | `Grid.dictionary_minimum`, `Grid.decoder_wiring`, `Grid.word_upper`, `Grid.chain_bound` | [Dictionary](Separation/Dictionary.lean), [Wiring](Separation/Wiring.lean), [Grid](Separation/Grid.lean) |
| Uniform row, representability and 11 coefficients | `Grid.block_exact`, `Grid.eleven_coefficients`, `Grid.normalization_on_grid`, `Grid.attention_on_grid`, `Grid.residual_on_grid` | [Grid](Separation/Grid.lean) |
| Bounded fan-in size and depth | `Arithmetic.mean_lower` | [Arithmetic](Separation/Arithmetic.lean) |

## Models and scope

- **Elementary circuits.** Set $B=\max(2,k,2r_\star)$. The constructors in `Graph.Gate` include polynomial gates, selection from a bounded list, reciprocals on their domain and roots specified by their power identities. The lemmas `Gate.sum` through `Gate.maximum` check the elementary operations. The lower bound even allows free affine combinations. The upper bound uses just constants, binary addition and multiplication. `Power.Computes` admits either a circuit or a cover by at most $3^s$ paths of cost at most $s$. The charged ternary tree gives such a cover by `Graph.Tree.cover`.
- **Networks.** Each file defines the particular affine arrays and nonzero coefficients of its construction. Disabled residual branches are omitted. The two-token weights may depend on the exponent or tolerance. The normalization stabilizer is fixed and positive. The posterior is the explicit Gaussian density ratio. `Posterior.posterior_eq_logistic` proves its logistic formula. The probabilistic identification of the continuous version is given in Appendix C.
- **Mean shift.** `Shift.AdmissibleProgram` represents a finite sequence of exponential or logarithm calls. Algebraic operations between calls are free for this resource. The admissible programs require defined reciprocals and logarithms on the input cube. Both minima are expressed with `IsLeast`. The lift uses $26n$ operations under the displayed evaluation order. The dense schedule costs $11n^2+323n$ including that lift. This cost applies to the specified schedule. The minima count only transcendental calls over all exact circuits.
- **Dyadic grid.** `Grid.GridGate` and `Grid.GridProgram` describe scalar operation types, with a separate gate for each output bit. Parents are in argument order. Raw inputs can be copied and computed parents must be distinct. Correctness and representability are required on the Boolean promise. `Grid.dictionary_minimum` has just the condition $q\ge3$. It follows by allowing a larger class for the chain argument and embedding the explicit word program. The ordered decoder uses every prior gate. Unused gates and arbitrary argument order in the lower-bound model do not improve the bound. The paper describes the correspondence with the externally specified gate tables.
- **Proof methods.** The statement in Lean can have a different derivation from the printed proof. For example, the polynomial bound for paths follows from a dimension count. The determinant follows by triangularizing the sampled monomials. Mean shift uses a regular point, a countable coefficient ring containing the circuit constants, and a generic line, in place of the fraction field of analytic functions on a box.

The formalization covers the mathematical claims above. It does not check the historical or novelty claims, reproduce the numerical experiments, certify floating-point behavior, or validate citation metadata.
