import Separation.Overview

/-! Calibration of the depth and diagonal restriction of all paid and free gates. -/
noncomputable section
namespace Separation.Overview
open Real Channel Mixed
variable {L H B κ l s : ℕ} {η : ℝ}

def index (L : ℕ) : ℕ := 2 ^ (2 ^ (L-2) : ℕ)

theorem index_ge_two (L : ℕ) : 2 ≤ index L := by
  have h : 0 < (2:ℕ)^(L-2) := by positivity
  exact Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ (2:ℕ)^(L-2) from h)

theorem index_log (L : ℕ) : log (index L) = (2:ℝ)^(L-2) * log 2 := by
  unfold index
  push_cast
  rw [log_pow]
  push_cast
  rfl

theorem depth_exact (hL : 9 ≤ L) : Stack.depth (index L) = L-1 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₇ : log 100 ≤ (7:ℝ) * log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 100)
      (by norm_num : (100:ℝ) ≤ 2^7)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hn : 0 < index L := by have := index_ge_two L; omega
  have hq : (8:ℝ) ≤ 2^(L-2) := by
    exact_mod_cast Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ L-2 by omega)
  let t := 1 + log (100 * (index L : ℝ)) / log 2
  have hb : (2:ℝ)^(L-2) < t ∧ t ≤ 2^(L-1) := by
    unfold t
    rw [log_mul (by norm_num) (by positivity), index_log, add_div,
      mul_div_cancel_right₀ _ h₂.ne', show L-1 = L-2+1 by omega, pow_succ]
    have hp := div_pos (log_pos (by norm_num : (1:ℝ)<100)) h₂
    have hu := (div_le_iff₀ h₂).mpr h₇
    constructor <;> linarith
  have ht : 0 < t := lt_trans (by positivity) hb.1
  apply (Nat.ceil_eq_iff (by omega : L-1 ≠ 0)).mpr
  rw [show L-1-1 = L-2 by omega, lt_div_iff₀ h₂, div_le_iff₀ h₂, ← log_pow, ← log_pow]
  exact ⟨log_lt_log (by positivity) hb.1, log_le_log ht hb.2⟩

theorem size_exact (hη : 0 < η) (hL : 9 ≤ L) :
    (Stack.parameters η (index L)).length = 20 * L - 11 := by
  rw [(realization hη (index_ge_two L)).2.2, depth_exact hL]
  omega

abbrev Inputs (H : ℕ) := Fin H → J
def coordinates (x : Inputs H) (i : Fin H) := (x i).val
def diagonal (H : ℕ) (p : J) : Inputs H := fun _ => p
def parallel (η : ℝ) (L : ℕ) (x : Inputs H) (i : Fin H) := S η (index L) (x i)

private theorem eval_diagonal {ρ : Lift H l} {T : Set (Inputs H → ℝ)} (hl : 0 < l)
    (h : Eval coordinates ρ B κ s T) :
    Trace Subtype.val B κ s ((fun u => u ∘ diagonal H) '' T) := by
  induction h with
  | input =>
    have he : ((fun u : Inputs H → ℝ => u ∘ diagonal H) ''
        Set.range (fun i a => coordinates a (ρ i))) = {fun p : J => p.val} := by
      ext f
      constructor
      · rintro ⟨u,⟨i,rfl⟩,rfl⟩
        rfl
      · intro hf
        rw [Set.mem_singleton_iff] at hf
        exact ⟨_,⟨⟨0,hl⟩,rfl⟩,hf.symm⟩
    rw [he]
    exact .input
  | step b _ hg ih =>
    rw [Set.image_insert_eq]
    refine .step (fun i => b i ∘ diagonal H) ih ?_
    apply hg.compose (diagonal H)
    intro u hu
    apply Graph.Degree.wire
    rcases hu with hu|⟨i,rfl⟩
    · exact Or.inl ⟨u,hu,rfl⟩
    · exact Or.inr ⟨i,rfl⟩

theorem restrict_output {ρ : Lift H l} {W : Dag.Values (Inputs H)} {g : Inputs H → ℝ}
    (hl : 0 < l) (h : Dag.Run coordinates ρ B κ s W) (hout : g ∈ W) :
    Computes Subtype.val B κ s (g ∘ diagonal H) := by
  obtain ⟨T,hT,hc⟩ := h.erase
  refine ⟨_,eval_diagonal hl hT,?_⟩
  rcases hc g hout with hg|⟨b,rfl⟩
  · exact ⟨fun _ => false,.wire (Set.mem_insert_of_mem _ ⟨g,hg,rfl⟩)⟩
  · exact ⟨b ∘ diagonal H,.wire (Set.mem_insert _ _)⟩

def coefficient (B κ : ℕ) := log 2 / (32 * log ((2:ℝ)^κ * (B:ℝ)^2))

theorem coefficient_pos (hB : 2 ≤ B) (κ : ℕ) : 0 < coefficient B κ := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hb : (2:ℝ) ≤ (B:ℝ) := by exact_mod_cast hB
  have hk : (1:ℝ) ≤ 2^κ := one_le_pow₀ (by norm_num)
  have ha : 1 < (2:ℝ)^κ * (B:ℝ)^2 :=
    (show (1:ℝ) < (B:ℝ)^2 by nlinarith).trans_le
      (le_mul_of_one_le_left (by positivity) hk)
  exact div_pos h₂ (mul_pos (by norm_num) (log_pos ha))

/-- Every coordinatewise relative approximation gives a scalar approximation
on the diagonal, including when the first output is Boolean. -/
theorem parallel_lower {ρ : Lift H l} {W : Dag.Values (Inputs H)}
    {g : Fin H → Inputs H → ℝ} (hB : 2 ≤ B) (hη : 0 < η) (hL : 9 ≤ L)
    (hH : 0 < H) (hl : 0 < l) (h : Dag.Run coordinates ρ B κ s W)
    (hout : ∀ i, g i ∈ W)
    (hr : ∀ x i, |g i x / parallel η L x i - 1| ≤ 1/20) :
    coefficient B κ * 2^L ≤ (s : ℝ) := by
  let i : Fin H := ⟨0,hH⟩
  have hlo := lower hB hη (index_ge_two L) (restrict_output hl h (hout i))
    (fun p => hr (diagonal H p) i)
  rw [index_log] at hlo
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₁₇ : log 122880 ≤ (17:ℝ) * log 2 := by
    have hu := log_le_log (by norm_num : (0:ℝ) < 122880)
      (by norm_num : (122880:ℝ) ≤ 2^17)
    rw [log_pow] at hu
    norm_num at hu
    exact hu
  have hq : (128:ℝ) ≤ 2^(L-2) := by
    exact_mod_cast Nat.pow_le_pow_right (n:=2) (by decide) (show 7 ≤ L-2 by omega)
  have hq' := mul_le_mul_of_nonneg_right hq h₂.le
  have he : (2:ℝ)^L = 2^(L-2)*4 := by
    conv => lhs; rw [show L = (L-2)+2 by omega, pow_add]
    norm_num
  have hp : 0 < 32 * log ((2:ℝ)^κ * (B:ℝ)^2) :=
    by
      by_contra! hh
      exact (coefficient_pos hB κ).not_ge (div_nonpos_of_nonneg_of_nonpos h₂.le hh)
  unfold coefficient
  rw [he, div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith
end Separation.Overview
