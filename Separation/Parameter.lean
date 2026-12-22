import Separation.Comparison

/-!
The exponential rates per nonzero coefficient for the L-token stack.
The denominator in both limits is the length of the actual parameter list.
-/
noncomputable section
namespace Separation.Comparison
open Real Filter Topology Overview
variable {η : ℝ} {B κ : ℕ} {M : ℕ → ℕ → Set ℕ}

/-- The count from the constructed network satisfies P_L / L → 20. -/
theorem parameters_per_block (hη : 0 < η) :
    Tendsto (fun L : ℕ => ((Stack.parameters η (index L)).length : ℝ) / L)
      atTop (𝓝 20) := by
  have h : Tendsto (fun L : ℕ => (20 : ℝ) - 11 / L) atTop (𝓝 20) := by
    simpa using (tendsto_const_nhds (x := (20 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with L hL
  have hpos : 0 < L := by omega
  rw [size_exact hη hL, Nat.cast_sub (by omega : 11 ≤ 20 * L)]
  push_cast
  field_simp

private theorem rescale {f : ℕ → ℝ} (hη : 0 < η)
    (hf : Tendsto (fun L => f L / L) atTop (𝓝 1)) :
    Tendsto (fun L => f L / (Stack.parameters η (index L)).length)
      atTop (𝓝 (1 / 20)) := by
  refine (hf.div (parameters_per_block hη) (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  exact div_div_div_cancel_right₀ (by positivity : (L : ℝ) ≠ 0) _ _

/-- The normalized base-two logarithm of the cost ratio tends to 1/20. -/
theorem parameter_rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M) :
    Tendsto (fun L => log (optimum M L / denominator η L) / log 2 /
      (Stack.parameters η (index L)).length) atTop (𝓝 (1 / 20)) :=
  rescale (f := fun L => log (optimum M L / denominator η L) / log 2)
    hη (rate hb hk hη h)

/-- The minimum cost itself has the same base-two rate per coefficient. -/
theorem cost_parameter_rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M) :
    Tendsto (fun L => log (optimum M L) / log 2 / (Stack.parameters η (index L)).length)
      atTop (𝓝 (1 / 20)) := by
  refine rescale (f := fun L => log (optimum M L) / log 2) hη ?_
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hc := coefficient_pos hb κ
  have hl : Tendsto (fun L : ℕ => log (coefficient B κ * 2^L) / log 2 / L)
      atTop (𝓝 1) := by
    simpa using Growth.log_power_rate hc 0
  have hu : Tendsto (fun L : ℕ => log ((L : ℝ) * 2^L) / log 2 / L)
      atTop (𝓝 1) := by
    have hlog : Tendsto (fun L : ℕ => log (L : ℝ) / L) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    have hsum := (Growth.log_power_rate (by norm_num : (0 : ℝ) < 1) 0).add
      (hlog.div_const (log 2))
    rw [zero_div, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    rw [pow_zero, div_one, one_mul,
      log_mul (by positivity : (L : ℝ) ≠ 0) (by positivity : (2 : ℝ)^L ≠ 0)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 9] with L hL
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (calibrated hb hk hη h hL).1) h₂.le) (by positivity)
  · filter_upwards [eventually_ge_atTop 9] with L hL
    obtain ⟨hlo,hup⟩ := calibrated hb hk hη h hL
    have hp : 0 < optimum M L := lt_of_lt_of_le (by positivity) hlo
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (log_le_log hp hup) h₂.le) (by positivity)

end Separation.Comparison
