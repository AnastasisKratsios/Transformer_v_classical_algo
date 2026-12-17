import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Separation.Mixed
import Separation.Stack

/-! Transfer to real gate counts and to the outputs of the actual networks. -/
noncomputable section
namespace Separation.Mixed
open Real
variable {κ s B : ℕ}

private theorem unbudget {c x : ℝ} (hx : 2 ≤ c * x) (h : c * x ≤ budget κ s) :
    c / (2*((κ:ℝ)+1)) * x ≤ (s:ℝ) := by
  unfold budget at h
  push_cast at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- The first two claims are proved for the larger tolerance 1/2. -/
theorem power_growth (κ B : ℕ) (hB : 2 ≤ B) :
    ∃ c > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ,
      (∀ g : Set.Icc (0:ℝ) (1/(4*√(n:ℝ))) → ℝ,
        Paths Subtype.val B κ s g →
        (∀ p, |g p / (1 - p.val)^n - 1| ≤ 1/2) → c * log n ≤ s) ∧
      (∀ g : Set.Icc (0:ℝ) (1/2) → ℝ,
        Paths Subtype.val B κ s g →
        (∀ p, |g p / (1 - p.val)^n - 1| ≤ 1/2) → c * log n ≤ s) ∧
      (∀ g : Set.Icc (0:ℝ) 1 → ℝ,
        Paths Subtype.val B κ s g →
        (∀ p, |g p - (1 - p.val)^n| ≤ 1/n) → c * log (log n) ≤ s) := by
  obtain ⟨c,hc,N,hN⟩ := Bounds.power_growth B hB
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (exp (2/c)))
  refine ⟨c/(2*(κ+1:ℝ)),by positivity,max N M,?_⟩
  intro n hn s
  obtain ⟨h1,h2,h3⟩ := hN n (max_le_iff.mp hn).1 (budget κ s)
  have he : exp (exp (2/c)) < (n:ℝ) := hM.trans_le (Nat.cast_le.mpr (max_le_iff.mp hn).2)
  have hel : exp (2/c) < log n := (lt_log_iff_exp_lt ((exp_pos _).trans he)).mpr he
  have hll : 2 / c < log (log n) := (lt_log_iff_exp_lt ((exp_pos _).trans hel)).mpr hel
  have hu : 2 ≤ c * log (log n) := by rw [mul_comm]; exact ((div_lt_iff₀ hc).mp hll).le
  have hl : 2 ≤ c * log n := hu.trans
    (mul_le_mul_of_nonneg_left (log_le_self ((exp_pos _).trans hel).le) hc.le)
  exact ⟨fun g h ha => unbudget hl (h1 g h.reduce ha),
         fun g h ha => unbudget hl (h2 g h.reduce ha),
         fun g h ha => unbudget hu (h3 g h.reduce ha)⟩

theorem posterior_not_exact (hB : 2 ≤ B) :
    ¬ Paths Subtype.val B κ s (fun t : Posterior.Domain => Posterior.posterior t) := by
  intro h
  exact lt_irrefl (0:ℝ) (Posterior.posterior_lower hB h.reduce
    (by norm_num : (0:ℝ) ≤ 1/24) (by simp)).1

theorem posterior_omega (κ B : ℕ) (hB : 2 ≤ B) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε ∈ Set.Ioc 0 δ, ∀ (s : ℕ) (g : Posterior.Domain → ℝ),
      Paths Subtype.val B κ s g → (∀ t, |g t - Posterior.posterior t| ≤ ε) →
      c * log (log (1/ε)) ≤ (s:ℝ) := by
  obtain ⟨c,hc,δ,hδ,ho⟩ := Posterior.posterior_omega hB
  refine ⟨c/(2*(κ+1:ℝ)),by positivity,min δ (exp (-exp (2/c))),by positivity,?_⟩
  intro ε hε s g h ha
  obtain ⟨he,hm⟩ := hε
  obtain ⟨hd,hx⟩ := le_min_iff.mp hm
  apply unbudget _ (ho ε ⟨he,hd⟩ _ g h.reduce ha)
  have hl := log_le_log he hx
  rw [log_exp] at hl
  have h1 : exp (2/c) ≤ log (1/ε) := by rw [one_div,log_inv]; linarith
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp,div_le_iff₀ hc,mul_comm] at h2
  exact h2

/-- Two relative errors of 1/20 compose to an error of at most 41/400. -/
theorem transfer {g y f : ℝ} (hy : |y/f-1| ≤ 1/20) (hg : |g/y-1| ≤ 1/20) :
    |g/f-1| ≤ 41/400 := by
  have hn : y ≠ 0 := by intro h; rw [h,zero_div] at hy; norm_num at hy
  have he : g/f = g/y * (y/f) := by rw [← mul_div_assoc,div_mul_cancel₀ _ hn]
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  obtain ⟨h3,h4⟩ := abs_le.mp hg
  have hl := mul_le_mul (show (19:ℝ)/20 ≤ g/y by linarith)
    (show (19:ℝ)/20 ≤ y/f by linarith) (by norm_num) (by linarith)
  have hu := mul_le_mul (show g/y ≤ (21:ℝ)/20 by linarith)
    (show y/f ≤ (21:ℝ)/20 by linarith) (by linarith) (by norm_num)
  rw [he,abs_le]
  constructor <;> linarith

theorem decompile_lower (κ B : ℕ) (hB : 2 ≤ B) :
    ∃ c > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ η > (0:ℝ), ∀ s : ℕ,
      (∀ g : Set.Icc (0:ℝ) (1/(4*√(n:ℝ))) → ℝ, Paths Subtype.val B κ s g →
        (∀ p, |g p / Head.block η (Head.powerWeights η n) p.val - 1| ≤ 1/20) →
        c * log n ≤ s) ∧
      (∀ g : Set.Icc (0:ℝ) (1/2) → ℝ, Paths Subtype.val B κ s g →
        (∀ p, |g p / Stack.network η n p.val - 1| ≤ 1/20) → c * log n ≤ s) := by
  obtain ⟨c,hc,N,hN⟩ := power_growth κ B hB
  refine ⟨c,hc,max 2 N,?_⟩
  intro n hn η hη s
  obtain ⟨hn2,hN'⟩ := max_le_iff.mp hn
  obtain ⟨h1,h2,_⟩ := hN n hN' s
  have ht := (Head.two_token_power η hη n hn2).2.2.1
  have hs := (Stack.one_token_stack hη hn2).1
  exact ⟨fun g h ha => h1 g h (fun p =>
    (transfer (ht p.val p.property) (ha p)).trans (by norm_num)),
    fun g h ha => h2 g h (fun p =>
    (transfer (hs p.val p.property.1 p.property.2) (ha p)).trans (by norm_num))⟩

theorem scaled_power {y f : ℝ} (hy : |y/f-1| ≤ 1/20) :
    |((399/400)*f)/y-1| ≤ 1/20 := by
  have he : (399/400)*f/y = (399/400)/(y/f) := by
    rw [div_div_eq_mul_div]
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hp : 0 < y/f := by linarith
  rw [he,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

private theorem constant_mem {s : ℕ} {S : Set (ℝ → ℝ)}
    (h : Arithmetic.Program s S) (c : ℝ) : (fun _ => c) ∈ S := by
  induction h with
  | input => exact Or.inr ⟨c,rfl⟩
  | add _ _ _ ih | mul _ _ _ ih => exact Set.mem_insert_of_mem _ ih

/-- A single extra multiplication suffices for the two direct upper bounds. -/
theorem decompile_upper {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) :
    ∃ s S, Arithmetic.Program s S ∧ (s:ℝ) ≤ 8 * log n + 1 ∧ ∃ g ∈ S,
      (∀ p ∈ Set.Icc (0:ℝ) (1 / (4 * √(n:ℝ))),
        |g p / Head.block η (Head.powerWeights η n) p - 1| ≤ 1/20) ∧
      (∀ p ∈ Set.Icc (0:ℝ) (1/2), |g p / Stack.network η n p - 1| ≤ 1/20) := by
  obtain ⟨s,S,h,hcost,hf⟩ := Bounds.power_upper n hn
  refine ⟨s+1,_,h.mul (constant_mem h (399/400)) hf,by push_cast; linarith,
    _,Set.mem_insert _ _,?_,?_⟩
  · exact fun p hp => scaled_power ((Head.two_token_power η hη n hn).2.2.1 p hp)
  · exact fun p hp => scaled_power ((Stack.one_token_stack hη hn).1 p hp.1 hp.2)

/-- Explicit comparison of 2^(P/20) and log n, using the actual parameter array. -/
theorem parameter_scale {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 2 ≤ n) :
    let P : ℝ := (Stack.parameters η n).length
    log n ≤ (2:ℝ) ^ (P/20) ∧ (2:ℝ) ^ (P/20) ≤ 128 * log n := by
  dsimp only
  rw [(Stack.one_token_stack hη hn).2.1]
  push_cast
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hU := Stack.block_count_bound hn
  have hL := (Stack.depth_bounds hn).2
  have he : log (n:ℝ) ≤ log ((2:ℝ) ^ (2 ^ Stack.depth n : ℕ)) :=
    log_le_log hn0 (by linarith)
  rw [log_pow] at he
  push_cast at he
  constructor
  · apply le_trans (b := (2:ℝ)^Stack.depth n)
    · exact he.trans (mul_le_of_le_one_right (by positivity)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
    · rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow (by norm_num),log_mul (by norm_num) hl.ne',
      show (128:ℝ) = 2^7 by norm_num,log_pow]
    push_cast
    have h1 : ((Stack.depth n:ℝ)+1 - 7) * log 2 ≤ log (log n) :=
      (le_div_iff₀ h2).mp (by linarith)
    linarith
end Separation.Mixed
