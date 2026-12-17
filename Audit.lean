import Separation
import Lean.Util.CollectAxioms

/-!
Traverse the kernel dependencies of every theorem and definition in every
imported module of the project, including private declarations.  Reject any
axiom outside the three standard ones listed here.  The visited set is shared
between roots for efficiency, as in Lean's own #print axioms implementation.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut mods := 0
  let mut thms := 0
  let mut decls := #[]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`Separation).isPrefixOf modName then
      mods := mods + 1
      for c in env.header.moduleData[i]!.constNames do
        match env.find? c with
        | some (.thmInfo _) =>
          thms := thms + 1
          decls := decls.push c
        | some (.defnInfo _) | some (.opaqueInfo _) => decls := decls.push c
        | some (.axiomInfo _) => throwError "Unexpected project axiom {c}"
        | _ => pure ()
  if thms == 0 then throwError "No project theorems found"
  let (_, st) := ((decls.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax}"
  logInfo m!"Audited {mods} project modules and {decls.size} declarations, including {thms} theorem declarations (including generated and private ones)."
  logInfo m!"Axiom union: {st.axioms}"

#print axioms Separation.Graph.graph
#print axioms Separation.Graph.Tree.graph
#print axioms Separation.Variation.variation
#print axioms Separation.Bounds.power_growth
#print axioms Separation.Bounds.power_upper
#print axioms Separation.Head.two_token_power
#print axioms Separation.Stack.one_token_stack
#print axioms Separation.Stack.block_count_bound
#print axioms Separation.Swish.two_unit_power
#print axioms Separation.Posterior.two_token_posterior
#print axioms Separation.Posterior.posterior_omega
#print axioms Separation.Posterior.posterior_not_exact
#print axioms Separation.Posterior.posterior_tree_not_exact
#print axioms Separation.Posterior.monomial_det
#print axioms Separation.Shift.exact_mean_shift
#print axioms Separation.Shift.dense_realization
#print axioms Separation.Grid.minimum_bound
#print axioms Separation.Grid.word_upper
#print axioms Separation.Grid.scalar_minimum
#print axioms Separation.Grid.decoder_wiring
#print axioms Separation.Grid.dictionary_minimum
#print axioms Separation.Grid.attention_on_grid
#print axioms Separation.Grid.block_exact
#print axioms Separation.Arithmetic.mean_lower
#print axioms Separation.Graph.graph_cover
#print axioms Separation.Mixed.select
#print axioms Separation.Mixed.Trace.freeze
#print axioms Separation.Mixed.Computes.freeze
#print axioms Separation.Mixed.Computes.graph
#print axioms Separation.Mixed.Paths.reduce
#print axioms Separation.Mixed.power_growth
#print axioms Separation.Mixed.posterior_omega
#print axioms Separation.Mixed.posterior_not_exact
#print axioms Separation.Mixed.transfer
#print axioms Separation.Mixed.decompile_lower
#print axioms Separation.Mixed.decompile_upper
#print axioms Separation.Mixed.parameter_scale
#print axioms Separation.Channel.row_sum
#print axioms Separation.Channel.binary
#print axioms Separation.Channel.apply_matrix
#print axioms Separation.Channel.onehot
#print axioms Separation.Channel.cost_eq
#print axioms Separation.Channel.Scalar.paid
#print axioms Separation.Channel.Scalar.total
#print axioms Separation.Ordered.power_wired
#print axioms Separation.Ordered.decompile_wired
#print axioms Separation.Shift.extract_open
#print axioms Separation.Shift.switched_free_minimum
#print axioms Separation.Shift.switched_tied_minimum
#print axioms Separation.Channel.mean_surjective
#print axioms Separation.Channel.mean_wiring
#print axioms Separation.MixedMean.card
#print axioms Separation.MixedMean.lower
#print axioms Separation.MixedMean.upper
#print axioms Separation.Dag.Run.factors
#print axioms Separation.Dag.Run.erase
#print axioms Separation.Dag.Run.scalar
#print axioms Separation.Dag.Run.mean_lower
#print axioms Separation.Grid.residue_scaled
#print axioms Separation.Grid.wired_mean_upper
