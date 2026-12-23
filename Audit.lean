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

#print axioms Separation.Mixed.Computes.graph
#print axioms Separation.Dag.Run.scalar
#print axioms Separation.Overview.algebraic
#print axioms Separation.Variation.variation
#print axioms Separation.Overview.logarithmic_variation
#print axioms Separation.Stack.one_token_stack
#print axioms Separation.Overview.realization
#print axioms Separation.Overview.direct_lower
#print axioms Separation.Overview.direct_upper
#print axioms Separation.Overview.min_bounds
#print axioms Separation.Overview.depth_exact
#print axioms Separation.Overview.size_exact
#print axioms Separation.Overview.restrict_output
#print axioms Separation.Overview.parallel_lower
#print axioms Separation.Overview.parallel_upper
#print axioms Separation.Stack.work_exact
#print axioms Separation.Stack.network_certificate
#print axioms Separation.Stack.affineSchedule_length
#print axioms Separation.Stack.active_iff
#print axioms Separation.Stack.sparseNetwork_eq
#print axioms Separation.Stack.measured_work
#print axioms Separation.Overview.cost_bounds
#print axioms Separation.Overview.denominator_bounds
#print axioms Separation.Overview.exponential_separation
#print axioms Separation.Overview.exponential_rate
#print axioms Separation.Layout.Arithmetic.run
#print axioms Separation.Layout.number_injective
#print axioms Separation.Layout.no_cycles
#print axioms Separation.Layout.connected
#print axioms Separation.Layout.sources
#print axioms Separation.Layout.source_injective
#print axioms Separation.Layout.sinks
#print axioms Separation.Layout.connected_upper
#print axioms Separation.Layout.witnessed_subset
#print axioms Separation.Comparison.bounds
#print axioms Separation.Comparison.calibrated
#print axioms Separation.Comparison.rate
#print axioms Separation.Comparison.exponential_separation
#print axioms Separation.Comparison.connected_separation
#print axioms Separation.Comparison.ratio
#print axioms Separation.Graph.Gate.polynomial
#print axioms Separation.Graph.Gate.sum
#print axioms Separation.Graph.Gate.product
#print axioms Separation.Graph.Gate.maximum
#print axioms Separation.Graph.Gate.absolute
#print axioms Separation.Graph.Gate.power
#print axioms Separation.Graph.Gate.root
#print axioms Separation.Graph.Gate.rootAbs
#print axioms Separation.Graph.Gate.inverse
#print axioms Separation.Mixed.select
#print axioms Separation.Dag.Run.constant
#print axioms Separation.Dag.Run.copy
#print axioms Separation.Comparison.token_bounds
#print axioms Separation.Comparison.schedule_bounds
#print axioms Separation.Comparison.parameter_scale
#print axioms Separation.Comparison.abstract_bounds
#print axioms Separation.Comparison.one_token_bounds
#print axioms Separation.Comparison.parameters_per_block
#print axioms Separation.Comparison.parameter_rate
#print axioms Separation.Comparison.cost_parameter_rate
#print axioms Separation.Comparison.work_at_depth
#print axioms Separation.Comparison.denominator_eq_work
#print axioms Separation.Comparison.size_gain_bounds
#print axioms Separation.Comparison.size_gain_rate
#print axioms Separation.Comparison.work_gain_rate
#print axioms Separation.Comparison.work_gain_div_pow
#print axioms Separation.Comparison.gain_log_bounds
#print axioms Separation.Comparison.joint_gain_rate
#print axioms Separation.Comparison.joint_gain_parameter_rate

#print axioms Separation.DirectSum.binary_degree_budget
#print axioms Separation.DirectSum.feature_suppression
#print axioms Separation.DirectSum.direct_sum_from_dimension
#print axioms Separation.DirectSum.uniform_direct_sum
#print axioms Separation.DirectSum.finite_mean_work
#print axioms Separation.DirectSum.depth14_work
#print axioms Separation.DirectSum.depth14_pass
#print axioms Separation.FloorRestriction.stack_cube
#print axioms Separation.FloorRestriction.stack_paid_lower
#print axioms Separation.FloorRestriction.total_lower
#print axioms Separation.FloorRestriction.conditional_floor_lower
#print axioms Separation.Comparison.sharp_token_bounds
#print axioms Separation.Comparison.sharp_ratios
#print axioms Separation.ProbabilityFloor.uniform_floor
#print axioms Separation.ProbabilityFloor.horner_denominator_pos
#print axioms Separation.ProbabilityFloor.audit64_cost
#print axioms Separation.ProbabilityFloor.audit64_original
#print axioms Separation.UpperCost.budget_bound
#print axioms Separation.UpperCost.uniform_cost
