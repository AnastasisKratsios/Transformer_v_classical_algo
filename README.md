# Tiny Language Models Can be Uninterpretable
## Exponential Lower Bounds for Approximate Decompilation

Lean 4 companion project for the free Boolean extension with charged input wiring. Version 2.0.0.

The project contains the [compilation log](verification/build.txt), [dependency record](verification/dependencies.txt), [scope and mathematical review](verification/Review.md) and a SHA-256 manifest. Validate the unpacked files with `sha256sum -c verification/SHA256SUMS` before rebuilding. All names below have the prefix `Separation.`.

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
| Preliminary register bound with free constants | `Arithmetic.binary_powering`, `Bounds.power_upper` | [Arithmetic](Separation/Arithmetic.lean), [Bounds](Separation/Bounds.lean) |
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

## Revised theorems and the charged lifting channel

All names have the prefix `Separation.`. The paper uses the evaluation convention of [Kratsios et al., Section 2.3.3 and Definition 2.6](https://arxiv.org/pdf/2606.26705v2) on the specified input set. The sparse wiring charge and free predicates are additional conventions of this manuscript.

| Mathematical claim | Checked declarations | Module |
| --- | --- | --- |
| Binary lift, converse, row sums, evaluation and cost | `Channel.binary`, `Channel.onehot`, `Channel.row_sum`, `Channel.apply_matrix`, `Channel.cost_eq` | [Channel](Separation/Channel.lean) |
| Topological lists, injective ordered parents, domain checks, arbitrary bit vertices | `Dag.Run.factors`, `Dag.Run.erase`, `Dag.Run.scalar`, `Channel.Scalar.paid`, `Channel.Scalar.total` | [Dag](Separation/Dag.lean) |
| Free predicates, selection, specialization, degree and charged paths | `Mixed.select`, `Mixed.Trace.freeze`, `Mixed.Computes.freeze`, `Mixed.Computes.graph`, `Mixed.Paths.reduce` | [Mixed](Separation/Mixed.lean) |
| Theorem 3.1 and Theorem 3.3 lower bounds | `Mixed.power_growth`, `Mixed.posterior_not_exact`, `Mixed.posterior_omega` | [Decompile](Separation/Decompile.lean) |
| Proposition 3.2, both network outputs and parameter scale | `Mixed.transfer`, `Mixed.decompile_lower`, `Mixed.scaled_power`, `Mixed.parameter_scale` | [Decompile](Separation/Decompile.lean) |
| Charged input, constants, copies and distinct product parents | `Ordered.power_wired`, `Ordered.decompile_wired` | [Ordered](Separation/Ordered.lean) |
| Theorem 3.4, free Boolean switching and exact call minima | `Shift.extract_open`, `Shift.switched_free_minimum`, `Shift.switched_tied_minimum` | [MixedShift](Separation/MixedShift.lean) |
| Proposition 3.5, necessary input wiring and real registers | `Channel.mean_surjective`, `Dag.Run.mean_lower`, `MixedMean.card`, `MixedMean.lower`, `MixedMean.upper` | [MixedMean](Separation/MixedMean.lean) |
| Charged grid evaluation, including the identity lift | `Grid.residue_scaled`, `Grid.accumulate_part`, `Grid.wired_mean_upper` | [GridWired](Separation/GridWired.lean) |

## How to read the statements

- `Channel.Lift d l` is the map from the $l$ lifted input positions to the $d$ coordinates. Each row of its binary matrix contains one nonzero. `Channel.onehot` proves the converse for nonnegative integer matrices. The cost used in the paper is $G=l+s$. Constants, projections and real selectors are paid vertices. Free predicates have one output bit. There is no uncharged real decoder.
- `Dag.Run` stores the values of the sources followed by the computation nodes in reverse topological order. A parent index points into the preceding list. The parent map is injective and each tuple belongs to the declared domain. A gate function on a partial domain may be extended arbitrarily outside that domain. The general lower bounds allow disconnected graphs, unused vertices and any output index. Every connected circuit with an ordered sink in the paper is covered. The formal model uses the algebraic operation witnesses in `Graph.Gate`. Irrelevant projection slots can be dropped. The identification of the external paper's syntax, its vertex labels and the mathematical witnesses here is explained in the paper and this document.
- In a scalar problem, apply `Dag.Run.scalar` to a positive lift and the selected output. Use `Channel.Scalar.paid` followed by `Mixed.Computes.paths` for the stronger gate-only bound, or `Channel.Scalar.total` for total cost. In `Mixed.Computes` a bit may be any function on the input set. At most $\kappa$ bit slots per real vertex and one final bit are exposed. The affine readout in this relaxation can use that single final bit. For trees `Mixed.Paths` even permits $3^s$ unrelated traces on arbitrary covering sets. The fixed-circuit degree estimate is $4(2^\kappa B^2)^s$. The coarse budget $(\kappa+1)s+1$ is sufficient for the existing lower-bound theorems.
- `Ordered.Program` is the upper-bound witness for a single lifted scalar. Its binary rules use a head parent and a vertex in the tail. The cost includes the input and the unary constant and projection vertices. The two upper bounds are $5+4\lfloor\log_2 n\rfloor$ and $7+4\lfloor\log_2 n\rfloor$. The lower and upper statements are separate inequalities. `Mixed.parameter_scale` uses real powers and the actual stack coefficient array. The array counts distinct blocks separately.
- The exact shift bound uses a different resource, the number of scalar exponential and logarithm calls. Freeze the finitely many bit values exposed to real computation or outputs. On each pattern substitute the bits as real constants, discard selectors and retain the same call list. Finite sums and products expand into binary operations. Absolute value is a maximum. Odd roots use the difference of positive-part roots of $x$ and $-x$, and even roots use their sum. Constants across all patterns form a finite set. This gives the semantic cover `Shift.switchedCounts` with possibly unrelated programs. Outside its assigned fibre each program uses totalized operations. `Shift.extract_open` and `Shift.program_lower_open` prove the lower bound in that larger model, while `Shift.exact_mean_shift` supplies admissible ordinary witnesses.
- On the Boolean promise, `Dag.Run.mean_lower` proves both the lifting and the paid-gate lower bounds. `MixedMean.Decode` describes the explicit decoder with a new bit, a constant, a product and a sum per digit. The grid results count all computation vertices for the word bound. The alternative construction in `GridWired` computes one shared scale, $n$ modular products and $n-1$ additions, hence $3n$ including its input. The statement about every input being needed uses only factorization through the lift. These upper witnesses are dedicated inductive programs. The paper supplies the explicit numbering, connectivity and sink checks.

## Models and scope

- **Elementary circuits.** Set $B=\max(2,k,2r_\star)$. The constructors in `Graph.Gate` include polynomial gates, selection from a bounded list, reciprocals on their domain and roots specified by their power identities. The lemmas `Gate.sum` through `Gate.maximum` check the elementary operations. The lower bound even allows free affine combinations of the real registers. The preliminary arithmetic lemmas allow repeated operands. Use the wired theorems for the final upper bounds. `Power.Computes` admits either a circuit or a cover by at most $3^s$ paths of cost at most $s$. The charged ternary tree gives such a cover by `Graph.Tree.cover`.
- **Networks.** Each file defines the particular affine arrays and nonzero coefficients of its construction. Disabled residual branches are omitted. The two-token weights may depend on the exponent or tolerance. The normalization stabilizer is fixed and positive. The posterior is the explicit Gaussian density ratio. `Posterior.posterior_eq_logistic` proves its logistic formula. The probabilistic identification of the continuous version is given in Appendix C.
- **Mean shift.** `Shift.AdmissibleProgram` represents a finite sequence of exponential or logarithm calls. Algebraic operations between calls are free for this resource. The admissible programs require defined reciprocals and logarithms on the input cube. Both minima are expressed with `IsLeast`. The lift uses $26n$ operations under the displayed evaluation order. The dense schedule costs $11n^2+323n$ including that lift. This cost applies to the specified schedule. The minima count only transcendental calls over all exact circuits.
- **Dyadic grid.** `Grid.GridGate` and `Grid.GridProgram` describe scalar operation types, with a separate gate for each output bit. Parents are in argument order. Raw inputs can be copied and computed parents must be distinct. Correctness and representability are required on the Boolean promise. `Grid.dictionary_minimum` has just the condition $q\ge3$. It follows by allowing a larger class for the chain argument and embedding the explicit word program. The ordered decoder uses every prior gate. Unused gates and arbitrary argument order in the lower-bound model do not improve the bound. The paper describes the correspondence with the externally specified gate tables.
- **Proof methods.** The statement in Lean can have a different derivation from the printed proof. For example, the polynomial bound for paths follows from a dimension count. The determinant follows by triangularizing the sampled monomials. Mean shift uses a regular point, a countable coefficient ring containing the circuit constants, and a generic line, in place of the fraction field of analytic functions on a box.

The certificate concerns the Lean statements above. The identification of the Gaussian posterior as a conditional probability, external model conventions, all prose and literature claims, and the original floating-point experiments are outside the kernel audit. The supplemental script `python3 verification/check_values.py` uses mpmath 1.3.0. It checks the 100-digit scalar formulas and the integer digit identities. Its reference output is in [values.txt](verification/values.txt).
