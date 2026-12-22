import Separation.Abstract
import Separation.Parameter

/-!
For H = L the minimum cost has two different comparison denominators.
The work is larger than the parameter count at every calibrated depth.
-/
noncomputable section
namespace Separation.Comparison
open Real Filter Topology Overview
variable {η : ℝ} {B κ L : ℕ} {M : ℕ → ℕ → Set ℕ}

theorem work_at_depth (hη : 0 < η) (hL : 9 ≤ L) :
    Stack.work η (index L) L = L * (84 * L - 29) ∧
    parameterCount η L ≤ Stack.work η (index L) L := by
  rw [Stack.work_exact hη (index_ge_two L), depth_exact hL,
    show 84 * (L-1) + 55 = 84 * L - 29 by omega]
  refine ⟨rfl, ?_⟩
  unfold parameterCount
  rw [size_exact hη hL]
  exact le_trans (by omega : 20 * L - 11 ≤ 84 * L - 29)
    (Nat.le_mul_of_pos_left _ (by omega))

theorem denominator_eq_work (hη : 0 < η) (hL : 9 ≤ L) :
    denominator η L = (Stack.work η (index L) L : ℝ) :=
  max_eq_right (Nat.cast_le.mpr (work_at_depth hη hL).2)

/-- Finite bounds with the number of nonzero coefficients as denominator. -/
theorem size_gain_bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M)
    (hL : 9 ≤ L) :
    coefficient B κ / 20 * 2^L / L ≤ optimum M L / parameterCount η L ∧
    optimum M L / parameterCount η L ≤ (2 : ℝ)^L / 18 := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hp : 18 * L ≤ parameterCount η L ∧ parameterCount η L ≤ 20 * L := by
    unfold parameterCount
    rw [size_exact hη hL]
    omega
  have hpl : 18 * (L : ℝ) ≤ parameterCount η L := by exact_mod_cast hp.1
  have hpu : (parameterCount η L : ℝ) ≤ 20 * (L : ℝ) := by exact_mod_cast hp.2
  have hp' : 0 < (parameterCount η L : ℝ) := lt_of_lt_of_le (by positivity) hpl
  have hc := coefficient_pos hb κ
  obtain ⟨hlo,hhi⟩ := calibrated hb hk hη h hL
  constructor
  · calc
      _ = coefficient B κ * 2^L / (20 * (L : ℝ)) := by field_simp
      _ ≤ _ := div_le_div₀ (le_trans (by positivity) hlo) hlo hp' hpu
  · calc
      _ ≤ (L : ℝ) * 2^L / (18 * (L : ℝ)) := div_le_div₀ (by positivity) hhi (by positivity) hpl
      _ = _ := by field_simp

/-- The parameter comparison has unit base-two rate per block. -/
theorem size_gain_rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M) :
    Tendsto (fun L => log (optimum M L / parameterCount η L) / log 2 / L)
      atTop (𝓝 1) := by
  have hc := coefficient_pos hb κ
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlo := Growth.log_power_rate (div_pos hc (by norm_num : (0 : ℝ) < 20)) 1
  simp only [pow_one] at hlo
  have hhi : Tendsto (fun L : ℕ => log ((2 : ℝ)^L / 18) / log 2 / L) atTop (𝓝 1) := by
    simpa only [pow_zero, div_one, one_div, inv_mul_eq_div] using
      Growth.log_power_rate (by norm_num : (0 : ℝ) < 1 / 18) 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 9] with L hL
    have hpos : 0 < L := by omega
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (size_gain_bounds hb hk hη h hL).1) h₂.le) (by positivity)
  · filter_upwards [eventually_ge_atTop 9] with L hL
    have hpos : 0 < L := by omega
    obtain ⟨h₁,h₂'⟩ := size_gain_bounds hb hk hη h hL
    have hp := lt_of_lt_of_le (by positivity) h₁
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (log_le_log hp h₂') h₂.le) (by positivity)

/-- The work comparison has the same base-two rate per block. -/
theorem work_gain_rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M) :
    Tendsto (fun L => log (optimum M L / Stack.work η (index L) L) / log 2 / L)
      atTop (𝓝 1) := by
  refine (rate hb hk hη h).congr' ?_
  filter_upwards [eventually_ge_atTop 9] with L hL
  rw [denominator_eq_work hη hL]

/-- The upper bound 2^L / L rules out a fixed positive multiple of 2^L. -/
theorem work_gain_div_pow (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M) :
    Tendsto (fun L => optimum M L / Stack.work η (index L) L / 2^L)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
  · filter_upwards with L
    unfold optimum
    positivity
  · filter_upwards [eventually_ge_atTop 9] with L hL
    rw [← denominator_eq_work hη hL]
    calc
      _ ≤ (2 : ℝ)^L / L / 2^L :=
        div_le_div_of_nonneg_right (ratio hb hk hη h hL).2 (by positivity)
      _ = 1 / (L : ℝ) := by
        have hpos : 0 < L := by omega
        field_simp

end Separation.Comparison
