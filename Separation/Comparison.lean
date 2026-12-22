import Separation.Inclusion

/-!
The comparison applies to every set of feasible costs which contains the
connected witnesses and lies inside the relaxed model. Both endpoints are
actual instances, by witnessed_subset. No axioms express these inclusions.
-/
noncomputable section
namespace Separation.Comparison
open Real Filter Topology Overview Layout
variable {η : ℝ} {B κ H n L : ℕ} {M : ℕ → ℕ → Set ℕ}

def Between (B κ : ℕ) (η : ℝ) (M : ℕ → ℕ → Set ℕ) :=
  ∀ H n, 0 < H → 2 ≤ n → witnessed H η n ⊆ M H n ∧ M H n ⊆ costs B κ H η n

theorem strict_model (hb : 2 ≤ B) (hk : 2 ≤ κ) :
    Between B κ η (fun H n => witnessed H η n) :=
  fun _ _ hh _ => ⟨Set.Subset.rfl,witnessed_subset hh hb hk⟩

theorem relaxed_model (hb : 2 ≤ B) (hk : 2 ≤ κ) :
    Between B κ η (fun H n => costs B κ H η n) :=
  fun _ _ hh _ => ⟨witnessed_subset hh hb hk,Set.Subset.rfl⟩

theorem bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M)
    (hh : 0 < H) (hn : 2 ≤ n) :
    let r := sInf (M H n)
    r ∈ M H n ∧ log n ≤ log 122880 + 4 * r * log ((2:ℝ)^κ * (B:ℝ)^2) ∧
      r ≤ H * (7 + 3 * Nat.log 2 n) := by
  obtain ⟨ha,hz⟩ := h H n hh hn
  obtain ⟨m,hm,hup⟩ := connected_upper hh hη hn
  have hr := Nat.sInf_mem (show (M H n).Nonempty from ⟨m,ha hm⟩)
  have hlo := (min_bounds hb hk hh hη hn).1
  have hs := Nat.sInf_le (hz hr)
  have hpos : 0 < 32 * log ((2:ℝ)^κ * (B:ℝ)^2) := by
    by_contra! hneg
    exact (coefficient_pos hb κ).not_ge
      (div_nonpos_of_nonneg_of_nonpos (log_pos (by norm_num : (1:ℝ)<2)).le hneg)
  have hlog : 0 ≤ log ((2:ℝ)^κ * (B:ℝ)^2) := by linarith
  exact ⟨hr,hlo.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num : (0:ℝ) ≤ 4)) hlog) _),
    (Nat.sInf_le (ha hm)).trans hup⟩

def optimum (M : ℕ → ℕ → Set ℕ) (L : ℕ) : ℝ := (sInf (M L (index L)) : ℕ)

/-- The token count is independent of the depth. The lower bound uses just
one coordinate. The upper construction pays for each of the H coordinates. -/
theorem token_bounds (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M)
    (hL : 9 ≤ L) (hH : 0 < H) :
    let r := sInf (M H (index L))
    r ∈ M H (index L) ∧ coefficient B κ * 2^L ≤ (r : ℝ) ∧
      r ≤ H * (7 + 3 * 2^(L-2)) ∧ r ≤ H * 2^L := by
  obtain ⟨hr,_,hu⟩ := bounds hb hk hη h hH (index_ge_two L)
  have hz := (h H _ hH (index_ge_two L)).2 hr
  obtain ⟨l,hl,ρ,s,W,g,run,he,hout,err⟩ := hz
  have hs : s ≤ sInf (M H (index L)) := by rw [← he,Channel.cost_eq]; omega
  have hlo := parallel_lower hb hη hL hH hl run hout err
  have hq : Nat.log 2 (index L) = 2^(L-2) := by
    unfold index
    rw [Nat.log_pow (by decide : 1 < 2)]
  rw [hq] at hu
  have heq : (2:ℕ)^L = 2^(L-2)*4 := by
    conv => lhs; rw [show L = (L-2)+2 by omega, pow_add]
    rfl
  have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show 7 ≤ L-2 by omega)
  exact ⟨hr,hlo.trans (Nat.cast_le.mpr hs),hu,hu.trans (Nat.mul_le_mul_left H (by omega))⟩

theorem calibrated (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M)
    (hL : 9 ≤ L) :
    coefficient B κ * 2^L ≤ optimum M L ∧ optimum M L ≤ (L:ℝ) * 2^L := by
  obtain ⟨_,lo,_,hi⟩ := token_bounds hb hk hη h hL (by omega : 0 < L)
  refine ⟨lo,?_⟩
  unfold optimum
  exact_mod_cast hi

private theorem calibrated_one (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) (hL : 9 ≤ L) :
    coefficient B κ * 2^L ≤ optimum M L ∧ optimum M L ≤ 1 * (L:ℝ) * 2^L := by
  simpa only [one_mul] using calibrated hb hk hη h hL

theorem ratio (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M)
    (hL : 9 ≤ L) :
    log 2 / (2688 * log ((2:ℝ)^κ * (B:ℝ)^2)) * 2^L / (L:ℝ)^2 ≤
      optimum M L / denominator η L ∧
    optimum M L / denominator η L ≤ (2:ℝ)^L / L := by
  have hh := Growth.ratio_bounds (g:=optimum M) (w:=denominator η)
    (by omega : 0 < L) (coefficient_pos hb κ) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<84)
    (calibrated_one hb hk hη h hL) (denominator_bounds hη hL)
  have he : coefficient B κ / 84 = log 2 / (2688 * log ((2:ℝ)^κ * (B:ℝ)^2)) := by
    unfold coefficient
    rw [div_div]
    congr 1
    ring
  simpa only [he,div_one,pow_one,one_mul] using hh

theorem rate (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (h : Between B κ η M) :
    Tendsto (fun L => log (optimum M L / denominator η L) / log 2 / L)
      atTop (𝓝 1) :=
  Growth.log_ratio_tendsto (coefficient_pos hb κ) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<84)
    ((eventually_ge_atTop 9).mono fun _ hL => calibrated_one hb hk hη h hL)
    ((eventually_ge_atTop 9).mono fun _ hL => denominator_bounds hη hL)

theorem exponential_separation (hb : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η)
    (h : Between B κ η M) :
    ∀ᶠ L : ℕ in atTop, 2^(L/2) ≤ optimum M L / denominator η L ∧
      optimum M L / denominator η L ≤ 2^(2*L) :=
  Growth.exponential_bounds (coefficient_pos hb κ) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<84)
    ((eventually_ge_atTop 9).mono fun _ hL => calibrated_one hb hk hη h hL)
    ((eventually_ge_atTop 9).mono fun _ hL => denominator_bounds hη hL)

theorem connected_separation (hη : 0 < η) :
    let C := optimum (fun H n => witnessed H η n)
    ∀ᶠ L : ℕ in atTop, 2^(L/2) ≤ C L / denominator η L ∧
      C L / denominator η L ≤ 2^(2*L) :=
  exponential_separation (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) hη
    (strict_model (by decide) (by decide))
end Separation.Comparison
