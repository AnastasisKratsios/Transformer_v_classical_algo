import Separation.FloorRestriction
import Separation.DirectSum
import Separation.Joint

/-!
# Calibrated rates conditional on the finite-grid estimate

The extra hypothesis below is the finite-grid consequence of Lemmas A.5 and A.6.
It is stated explicitly for every feasible cost. In particular, it is not an
axiom added to the original circuit model. This file checks the deduction of
both sharp ratios, including the comparison with the original schedule.
-/
noncomputable section
namespace Separation.Comparison
open Real Overview
variable {η A : ℝ} {B κ H L : ℕ} {M : ℕ → ℕ → Set ℕ}

def gridRadius (L : ℕ) : ℝ := 2 ^ ((2:ℕ)^(L-3)-3)

def FullGrid (A : ℝ) (M : ℕ → ℕ → Set ℕ) (H L : ℕ) : Prop :=
  ∀ g ∈ M H (index L), 1 ≤ A^g * (4 * exp 1 / gridRadius L)^H

theorem radius_eq (hL : 9 ≤ L) :
    (index L : ℝ) = 64 * gridRadius L ^ 2 := by
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show 6 ≤ L-3 by omega)
  have hexp : (2:ℕ)^(L-2) = 6 + (2^(L-3)-3)*2 := by
    rw [show L-2=L-3+1 by omega, pow_succ]
    omega
  unfold index gridRadius
  push_cast
  rw [hexp, pow_add, pow_mul]
  norm_num

theorem log_scale (hL : 9 ≤ L) :
    (2:ℝ)^L * log 2 / 16 ≤ (log (index L) - log 128)/2 - log (4 * exp 1) := by
  have hp : (128:ℝ) ≤ 2^(L-2) := by
    exact_mod_cast Nat.pow_le_pow_right (n:=2) (by decide) (show 7 ≤ L-2 by omega)
  have hpow : (2:ℝ)^L = 2^(L-2)*4 := by
    conv => lhs; rw [show L=L-2+2 by omega, pow_add]
    norm_num
  have he : exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hx := log_le_log (exp_pos 1) he.le
  rw [log_exp, show (4:ℝ)=2^2 by norm_num,log_pow] at hx
  rw [index_log,hpow,log_mul (by norm_num) (by positivity),log_exp,
    show (4:ℝ)=2^2 by norm_num,log_pow,show (128:ℝ)=2^7 by norm_num,log_pow]
  push_cast at hx ⊢
  nlinarith [mul_le_mul_of_nonneg_right hp (log_pos (by norm_num : (1:ℝ)<2)).le]

def sharpConstant (A : ℝ) : ℝ := log 2 / (16 * log A)

theorem sharpConstant_pos (hA : 1 < A) : 0 < sharpConstant A :=
  div_pos (log_pos (by norm_num)) (mul_pos (by norm_num) (log_pos hA))

theorem sharp_token_bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (hL : 9 ≤ L) (hH : 0 < H) (hA : 1 < A)
    (grid : FullGrid A M H L) :
    let g := sInf (M H (index L))
    sharpConstant A * H * 2^L ≤ (g : ℝ) ∧ (g:ℝ) ≤ (H:ℝ)*2^L := by
  obtain ⟨hmem,_,_,hu⟩ := token_bounds hb hk hη h hL hH
  have hr : 0 < gridRadius L := by unfold gridRadius; positivity
  have hi : 0 < (index L : ℝ) := by rw [radius_eq hL]; positivity
  have hsc : (index L : ℝ) ≤ 128 * gridRadius L^2 := by
    rw [radius_eq hL]; nlinarith [sq_nonneg (gridRadius L)]
  have hl := DirectSum.work_lower_at_scale hA hr hi hsc (grid _ hmem)
  have hg := (mul_le_mul_of_nonneg_left (log_scale hL) (Nat.cast_nonneg H)).trans hl
  constructor
  · calc
      _ = (H:ℝ) * (2^L * log 2 / 16) / log A := by
        unfold sharpConstant
        have := log_pos hA
        field_simp
      _ ≤ _ := (div_le_iff₀ (log_pos hA)).mpr hg
  · exact_mod_cast hu

/-- The parameter ratio grows as 2^L and the work ratio as 2^L/L. -/
theorem sharp_ratios (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (hL : 9 ≤ L) (hA : 1 < A) (grid : FullGrid A M L L) :
    let P := (parameterCount η L : ℝ)
    let W := denominator η L
    let G := optimum M L
    sharpConstant A / 20 * 2^L ≤ G / P ∧ G / P ≤ (2:ℝ)^L / 18 ∧
    sharpConstant A / 84 * 2^L / L ≤ G / W ∧ G / W ≤ (2:ℝ)^L / L := by
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hp : 0 < parameterCount η L ∧ parameterCount η L ≤ 20 * L := by
    unfold parameterCount
    rw [size_exact hη hL]
    omega
  have hp0 : 0 < (parameterCount η L:ℝ) := by exact_mod_cast hp.1
  have hpu : (parameterCount η L:ℝ) ≤ 20 * L := by exact_mod_cast hp.2
  have hw0 : 0 < denominator η L := hp0.trans_le (le_max_left _ _)
  have hwu : denominator η L ≤ 84 * (L:ℝ)^2 := by
    rw [denominator_eq_work hη hL, (work_at_depth hη hL).1]
    have hnat : L * (84 * L - 29) ≤ 84 * L^2 := by
      calc
        _ ≤ L * (84 * L) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = _ := by ring
    exact_mod_cast hnat
  have hlo : sharpConstant A * L * 2^L ≤ optimum M L :=
    (sharp_token_bounds hb hk hη h hL (by omega : 0<L) hA grid).1
  have hc := sharpConstant_pos hA
  refine ⟨?_,(size_gain_bounds hb hk hη h hL).2,?_,(ratio hb hk hη h hL).2⟩
  · calc
      _ = sharpConstant A * L * 2^L / (20 * (L:ℝ)) := by field_simp
      _ ≤ _ := div_le_div₀ (le_trans (by positivity) hlo) hlo hp0 hpu
  · calc
      _ = sharpConstant A * L * 2^L / (84 * (L:ℝ)^2) := by field_simp
      _ ≤ _ := div_le_div₀ (le_trans (by positivity) hlo) hlo hw0 hwu
end Separation.Comparison

namespace Separation.FloorRestriction
open Real Overview

/-- Finite-grid estimate needed beyond the constant regime. It is the pointwise
specialization of the paper's joint estimate, with all H coordinates successful.
This explicitly records the unformalized circuit-to-grid step. -/
def GridBound (H s : ℕ) (A b : ℝ) : Prop :=
  128 ≤ b → ∃ r : ℝ, 0 < r ∧ b ≤ 128 * r^2 ∧
    1 ≤ A^s * (4 * exp 1 / r)^H

def lossConstant (A : ℝ) : ℝ :=
  log 130 + log 128 + 2 * log (4 * exp 1) + 2 * log A

theorem lossConstant_pos {A : ℝ} (hA : 1 < A) : 0 < lossConstant A := by
  have he : 0 < log (4 * exp 1) := log_pos (by linarith [Real.add_one_le_exp 1])
  unfold lossConstant
  linarith [log_pos hA, log_pos (show (1:ℝ)<130 by norm_num),
    log_pos (show (1:ℝ)<128 by norm_num)]

theorem floor_scale_bound {b A : ℝ} {H s : ℕ} (hA : 1 < A) (hb : 0 ≤ b)
    (hs : H ≤ s) (grid : GridBound H s A b) :
    (H:ℝ) * log (2+b) ≤ (s:ℝ) * lossConstant A := by
  have hhs : (H:ℝ) ≤ s := by exact_mod_cast hs
  have he : 0 < log (4 * exp 1) := log_pos (by linarith [Real.add_one_le_exp 1])
  have hf := log_pos (show (1:ℝ)<128 by norm_num)
  have h130 := log_pos (show (1:ℝ)<130 by norm_num)
  have ha := log_pos hA
  unfold lossConstant
  by_cases hbig : 128 ≤ b
  · obtain ⟨r,hr,hrb,hgrid⟩ := grid hbig
    have hwork := DirectSum.work_lower_at_scale hA hr (by linarith : 0 < b) hrb hgrid
    have hx := log_le_log (show 0 < 2+b by linarith) (show 2+b ≤ 130*b by linarith)
    rw [log_mul (by norm_num) (by linarith)] at hx
    have hz : 0 ≤ log 130 + log 128 + 2 * log (4 * exp 1) := by linarith
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg H),
      mul_le_mul_of_nonneg_right hhs hz]
  · have hx := log_le_log (show 0 < 2+b by linarith) (show 2+b ≤ 130 by linarith)
    apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg H)).trans
    exact mul_le_mul hhs (by linarith) h130.le (Nat.cast_nonneg s)

/-- One bound for both stack and power targets, including τ = 0. For rates
below 128 no rank premise is used. -/
theorem conditional_floor_lower {H n l B κ s : ℕ} {τ A : ℝ}
    {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    {y : J → ℝ} {g : Fin H → Inputs H → ℝ}
    (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hy : Rel y (F n) (1/20))
    (h : Dag.Run coordinates ρ B κ s W) (hout : ∀ i, g i ∈ W)
    (hg : ∀ x i, Pass τ (g i x) (y (x i)))
    (hA : 1 < A) (grid : GridBound H s A (rate n τ)) :
    (H:ℝ) * log (2 + rate n τ) / lossConstant A ≤ s :=
  (div_le_iff₀ (lossConstant_pos hA)).mpr
    (floor_scale_bound hA (rate_bounds n hτ hτ').1
      (paid_at_least_outputs hn hτ' hy h hout hg) grid)

end Separation.FloorRestriction
