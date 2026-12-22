import Separation.Gain

/-! The two choices of denominator in the abstract. -/
noncomputable section
namespace Separation.Comparison
open Real Filter Topology Overview
variable {η : ℝ} {B κ L : ℕ} {M : ℕ → ℕ → Set ℕ}

/-- A pointwise logarithmic bound, valid for either denominator at each depth.
The additive constant depends on the gate dictionary alone. -/
theorem gain_log_bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (hL : 9 ≤ L) {D : ℝ}
    (hd : D = parameterCount η L ∨ D = Stack.work η (index L) L) :
    (L:ℝ) - 2 * log L / log 2 + log (coefficient B κ / 84) / log 2 ≤
      log (optimum M L / D) / log 2 ∧
      log (optimum M L / D) / log 2 ≤ L := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hc := coefficient_pos hb κ
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hge : (L:ℝ) ≤ D := by
    have hl : L ≤ parameterCount η L := by
      unfold parameterCount
      rw [size_exact hη hL]
      omega
    rcases hd with rfl|rfl
    · exact_mod_cast hl
    · exact_mod_cast hl.trans (work_at_depth hη hL).2
  have hle : D ≤ 84 * (L:ℝ)^2 := by
    apply le_trans _ (denominator_bounds hη hL).2
    rcases hd with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hd' := hp.trans_le hge
  obtain ⟨ha,hb'⟩ := calibrated hb hk hη h hL
  have hg : 0 < optimum M L := lt_of_lt_of_le (by positivity) ha
  have hl : coefficient B κ / 84 * 2^L / (L:ℝ)^2 ≤ optimum M L / D := by
    calc
      _ = coefficient B κ * 2^L / (84 * (L:ℝ)^2) := by field_simp
      _ ≤ _ := div_le_div₀ hg.le ha hd' hle
  have hu : optimum M L / D ≤ 2^L := by
    rw [div_le_iff₀ hd',mul_comm]
    exact hb'.trans (mul_le_mul_of_nonneg_right hge (by positivity))
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right (log_le_log (by positivity) hl) h₂.le)
    rw [log_div (by positivity : coefficient B κ / 84 * (2:ℝ)^L ≠ 0) (by positivity),log_mul (by positivity) (by positivity),
        log_pow, log_pow]
    push_cast
    field_simp
    exact le_of_eq (by ring)
  · apply le_trans (div_le_div_of_nonneg_right (log_le_log (by positivity) hu) h₂.le)
    rw [log_pow,mul_div_cancel_right₀ _ h₂.ne']

/-- A single limit even if the denominator is chosen separately at each L. -/
theorem joint_gain_rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (D : ℕ → ℝ)
    (hd : ∀ L, 9 ≤ L → D L = parameterCount η L ∨ D L = Stack.work η (index L) L) :
    Tendsto (fun L => log (optimum M L / D L) / log 2 / L) atTop (𝓝 1) := by
  apply tendsto_def.mpr
  intro S hs
  have hp := (size_gain_rate hb hk hη h).eventually hs
  have hw := (work_gain_rate hb hk hη h).eventually hs
  filter_upwards [eventually_ge_atTop 9,hp,hw] with L hL hP hW
  change log (optimum M L / D L) / log 2 / L ∈ S
  rcases hd L hL with hD|hD
  · rw [hD]; exact hP
  · rw [hD]; exact hW

theorem joint_gain_parameter_rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (D : ℕ → ℝ)
    (hd : ∀ L, 9 ≤ L → D L = parameterCount η L ∨ D L = Stack.work η (index L) L) :
    Tendsto (fun L => log (optimum M L / D L) / log 2 / parameterCount η L)
      atTop (𝓝 (1 / 20)) := by
  refine ((joint_gain_rate hb hk hη h D hd).div (parameters_per_block hη)
    (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  exact div_div_div_cancel_right₀ (by positivity : (L : ℝ) ≠ 0) _ _

end Separation.Comparison
