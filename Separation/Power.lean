import Separation.Arithmetic
import Separation.Graph
import Separation.Variation
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Explicit gate lower bounds for the binomial zero probability on the three intervals.
The hypotheses apply to a straight-line trace or to at most 3^s traces on arbitrary
covering subsets of the input interval. Each path may contain up to s algebraic gates.
-/

noncomputable section

namespace Separation.Power

open Real Polynomial Graph

variable {α : Type} {B s : ℕ}

/-- A single computation or a family of computations chosen on covering sets.
The second case relaxes the constraint of at most s total operations per path
by allowing s algebraic operations in addition to the branch choices. -/
def Computes (t : α → ℝ) (B s : ℕ) (g : α → ℝ) : Prop :=
  (∃ S, Circuit t B s S ∧ Degree S 1 g) ∨
  (∃ m ≤ 3 ^ s, ∃ U : Fin m → Set α, (∀ x, ∃ i, x ∈ U i) ∧
    ∀ i, ∃ k ≤ s, ∃ S, Circuit (fun x : U i => t x) B k S ∧
      Degree S 1 (fun x : U i => g x))

theorem Computes.of_circuit {t g : α → ℝ} {S : Set (α → ℝ)}
    (hc : Circuit t B s S) (hg : Degree S 1 g) : Computes t B s g :=
  Or.inl ⟨S, hc, hg⟩

theorem Computes.of_tree {t g : α → ℝ} (h : Tree B s {t} g) : Computes t B s g := by
  obtain ⟨U, hcov, hc⟩ := h.cover
  let e := Fintype.equivFin (Fin s → Fin 3)
  refine Or.inr ⟨Fintype.card (Fin s → Fin 3), by simp, fun i => U (e.symm i), ?_,
    fun i => hc (e.symm i)⟩
  intro x
  obtain ⟨i, hi⟩ := hcov x
  exact ⟨e i, by simpa using hi⟩

/-- Each binary arithmetic instruction gives one algebraic gate. The initial
registers are the variable and arbitrary constants, each of degree at most one. -/
theorem arithmetic_circuit (t : α → ℝ) (hB : 2 ≤ B) {S : Set (ℝ → ℝ)}
    (h : Arithmetic.Program s S) :
    ∃ T, Circuit t B s T ∧ ∀ f ∈ S, Degree T 1 (f ∘ t) := by
  have h1 : 1 ≤ B := by omega
  induction h with
  | input =>
    refine ⟨_, Circuit.input, ?_⟩
    intro f hf
    rcases hf with rfl | ⟨c,rfl⟩
    · exact Degree.wire (Set.mem_singleton t)
    · exact Degree.const c 1
  | @add m S u v _ hu hv ih =>
    obtain ⟨T, hc, hr⟩ := ih
    have hz : Gate T B ((u+v) ∘ t) :=
      Gate.polynomial h1 (((hr _ hu).add (hr _ hv)).mono h1)
    refine ⟨_, hc.append hz, ?_⟩
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | h'
    · exact Degree.wire (Set.mem_insert _ _)
    · exact (hr _ h').monoSet (Set.subset_insert _ _)
  | @mul m S u v _ hu hv ih =>
    obtain ⟨T, hc, hr⟩ := ih
    have hz : Gate T B ((u*v) ∘ t) :=
      Gate.polynomial h1 (((hr _ hu).mul (hr _ hv)).mono hB)
    refine ⟨_, hc.append hz, ?_⟩
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | h'
    · exact Degree.wire (Set.mem_insert _ _)
    · exact (hr _ h').monoSet (Set.subset_insert _ _)

/-- The exact upper bound holds on any restriction of the input variable. -/
theorem power_upper (t : α → ℝ) (hB : 2 ≤ B) (n : ℕ) (hn : 1 ≤ n) :
    ∃ s ≤ 2 + 2 * Nat.log 2 n, ∃ S, Circuit t B s S ∧
      Degree S 1 (fun x => (1 - t x) ^ n) := by
  obtain ⟨s,T,ht,hs,hf⟩ := Arithmetic.binary_powering n hn
  obtain ⟨S,hc,hr⟩ := arithmetic_circuit t hB ht
  exact ⟨s,hs,S,hc,hr _ hf⟩

private theorem value_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (t : Set.Icc (0:ℝ) 1) :
    0 < 1 - a * t.val := by
  have ht := mul_le_mul_of_nonneg_left t.property.2 ha
  linarith

private theorem log_gap {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hx : x ≤ 1) :
    x - y ≤ log x - log y := by
  have hx' := hy.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx')
  rw [log_div hy.ne' hx'.ne'] at h
  have h' : x - y ≤ 1 - y / x := by
    rw [le_sub_comm, div_le_iff₀ hx']
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx)]
  linarith

private theorem log_change (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (t u : Set.Icc (0 : ℝ) 1) (htu : t.val ≤ u.val) :
    n * a * |t.val - u.val| ≤
      |log ((1 - a * t.val) ^ n) - log ((1 - a * u.val) ^ n)| := by
  have h := log_gap (value_pos ha ha' u)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htu ha) 1)
    (sub_le_self 1 (mul_nonneg ha t.property.1))
  rw [log_pow, log_pow, abs_of_nonpos (sub_nonpos.mpr htu)]
  apply le_trans _ (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem binomial_secant (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (t u : Set.Icc (0 : ℝ) 1) :
    n * a * |t.val - u.val| ≤
      |log ((1 - a * t.val) ^ n) - log ((1 - a * u.val) ^ n)| := by
  rcases le_total t.val u.val with h | h
  · exact log_change n ha ha' t u h
  · rw [abs_sub_comm t.val u.val, abs_sub_comm (log _) (log _)]
    exact log_change n ha ha' u t h

/-- Converting 1/n absolute error on the interval of length log(n)/(4n). -/
theorem absolute_to_relative {n : ℕ} (hn : 400 ≤ n) (p g : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ log n / (4 * n)) (hg : |g - (1 - p) ^ n| ≤ 1 / n) :
    |g / (1 - p) ^ n - 1| ≤ 1 / 20 := by
  have hn' : (400:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ha : p * (4 * n) ≤ log n := (le_div_iff₀ (by positivity)).mp hp'
  have hhalf : p ≤ 1/2 := by
    have h : p ≤ 1/4 := by
      apply hp'.trans
      rw [div_le_iff₀ (by positivity)]
      linarith only [log_le_sub_one_of_pos hn0]
    linarith
  have hpos : 0 < 1 - p := by linarith
  have hlog : -(2 * p) ≤ log (1 - p) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at h
    have hu : (1 - p)⁻¹ ≤ 1 + 2 * p := by
      rw [← one_div, div_le_iff₀ hpos]
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hhalf)]
    linarith only [hu, h]
  have hf : 0 < (1 - p) ^ n := pow_pos hpos _
  have hs : 0 < √(n : ℝ) := sqrt_pos_of_pos hn0
  have hlow : (√(n : ℝ))⁻¹ ≤ (1 - p) ^ n := by
    rw [← log_le_log_iff (inv_pos.mpr hs) hf, log_inv, log_sqrt hn0.le, log_pow]
    linarith only [ha, mul_le_mul_of_nonneg_left hlog hn0.le]
  have h20 : 20 ≤ √(n : ℝ) := by
    rw [← sq_le_sq₀ (by norm_num) hs.le, sq_sqrt hn0.le]
    norm_num
    exact hn
  rw [div_sub_one hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf]
  calc
    _ ≤ 1 / (n:ℝ) := hg
    _ = 1 / (√(n : ℝ) * √(n : ℝ)) := by rw [Real.mul_self_sqrt hn0.le]
    _ ≤ 1 / (20 * √(n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h20 hs.le)
    _ = 1 / 20 * (√(n : ℝ))⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by norm_num)

theorem Computes.rescale {β : Type} {t g : α → ℝ} (h : Computes t B s g)
    (φ : β → α) (x : β → ℝ) (a : ℝ) (he : ∀ u, t (φ u) = a * x u) :
    Computes x B s (g ∘ φ) := by
  rcases h with ⟨S, hc, hg⟩ | ⟨m, hm, U, hcov, hc⟩
  · obtain ⟨T, ht, hd⟩ := hc.rescale φ x a he
    exact Or.inl ⟨T, ht, hd 1 g hg⟩
  · let V : Fin m → Set β := fun i => φ ⁻¹' U i
    refine Or.inr ⟨m, hm, V, fun y => hcov (φ y), ?_⟩
    intro i
    obtain ⟨k, hk, S, hs, hg⟩ := hc i
    let ψ : V i → U i := fun u => ⟨φ u.val, u.property⟩
    obtain ⟨T, ht, hd⟩ := hs.rescale ψ (fun y : V i => x y.val) a (fun y => he y.val)
    exact ⟨k, hk, T, ht, hd 1 _ hg⟩

theorem Computes.equation {t g : α → ℝ} (hB : 2 ≤ B) (h : Computes t B s g) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 2 * (3 * B ^ 2) ^ s ∧
      ∃ q : Fin (D+1) → ℝ[X], q ≠ 0 ∧ (∀ j, (q j).natDegree ≤ D) ∧
        ∀ x : α, ∑ j, (q j).eval (t x) * g x ^ (j:ℕ) = 0 := by
  have hb : 0 < B := by omega
  rcases h with ⟨S, hc, hg⟩ | ⟨m, hm, U, hcov, hc⟩
  · refine ⟨2 * B ^ (2*s), Nat.succ_le_of_lt (by positivity), ?_, graph hB hc hg rfl⟩
    rw [pow_mul]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) s)
  · exact ⟨2 * (3 * B ^ 2) ^ s, Nat.succ_le_of_lt (by positivity), le_rfl,
      graph_paths (t:=t) (g:=g) hB rfl U hcov (by simpa only [Fintype.card_fin]) hc⟩

private theorem degree_cost {D : ℕ} (hd : 1 ≤ D) (hD : D ≤ 2 * (3 * B ^ 2) ^ s) :
    120 * (D:ℝ)^3 * log (2 * D) ≤ 3840 * (3 * (B:ℝ)^2)^(4*s) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hD' : (D:ℝ) ≤ 2 * (3 * (B:ℝ)^2)^s := by exact_mod_cast hD
  calc
    _ ≤ 120 * (D:ℝ)^3 * (2 * D) :=
      mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
    _ = 240 * (D:ℝ)^4 := by ring
    _ ≤ 240 * (2 * (3 * (B:ℝ)^2)^s)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le hD' 4) (by norm_num)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm s 4]; ring

/-- A uniform gate estimate after restricting the original interval to [0,a]. -/
theorem restricted_bound (hB : 2 ≤ B) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hab : a ≤ b) (g : Set.Icc (0:ℝ) b → ℝ) (hc : Computes Subtype.val B s g)
    (hrel : ∀ p : Set.Icc (0:ℝ) b, p.val ≤ a → |g p / (1 - p.val) ^ n - 1| ≤ 1/2) :
    n * a ≤ 3840 * (3 * (B:ℝ)^2)^(4*s) := by
  let φ : Set.Icc (0:ℝ) 1 → Set.Icc (0:ℝ) b := fun t =>
    ⟨a * t.val, mul_nonneg ha t.property.1, (mul_le_of_le_one_right ha t.property.2).trans hab⟩
  have hr := hc.rescale φ Subtype.val a (fun _ => rfl)
  obtain ⟨D, hd, hD, q, hq, hdeg, he⟩ := hr.equation hB
  apply le_trans _ (degree_cost hd hD)
  exact Variation.variation hd (fun t => (1 - a * t.val) ^ n) (g ∘ φ) (n*a)
    (fun t => pow_pos (value_pos ha ha' t) n)
    (fun t => hrel (φ t) (mul_le_of_le_one_right ha t.property.2))
    (binomial_secant n ha ha') q hq hdeg he

private theorem log_cost (hB : 2 ≤ B) {x C : ℝ} (hx : 0 < x) (hC : 0 < C)
    (h : x ≤ C * (3 * (B:ℝ)^2)^(4*s)) :
    log x ≤ log C + 4 * s * log (3 * (B:ℝ)^2) := by
  have hb : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have h' := log_le_log hx h
  rw [log_mul hC.ne' (by positivity), log_pow] at h'
  push_cast at h'
  exact h'

private theorem log_base_pos (hB : 2 ≤ B) : 0 < log (3 * (B:ℝ)^2) := by
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  exact log_pos (by nlinarith)

/-- Fixed relative tolerance on the shrinking rare-failure interval. -/
theorem rare_lower (hB : 2 ≤ B) (n : ℕ) (hn : 2 ≤ n)
    (g : Set.Icc (0:ℝ) (1 / (4 * √(n:ℝ))) → ℝ) (hc : Computes Subtype.val B s g)
    (hrel : ∀ p, |g p / (1 - p.val) ^ n - 1| ≤ 1/2) :
    (log n - 2 * log 15360) / (8 * log (3 * (B:ℝ)^2)) ≤ (s:ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs : 0 < √(n:ℝ) := sqrt_pos_of_pos hn0
  have hs' : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by linarith)
  have ha : 1 / (4 * √(n:ℝ)) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h := restricted_bound hB n _ _ (by positivity) ha le_rfl g hc (fun p _ => hrel p)
  have he : n * (1 / (4 * √(n:ℝ))) = √(n:ℝ) / 4 := by
    field_simp
    rw [sq_sqrt hn0.le]
  rw [he] at h
  have hl := log_cost (s := s) hB hs (show (0:ℝ) < 15360 by norm_num) (by linarith only [h])
  rw [log_sqrt hn0.le] at hl
  have hb := log_base_pos hB
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl]

/-- Fixed relative tolerance on [0,1/2]. -/
theorem fixed_lower (hB : 2 ≤ B) (n : ℕ) (hn : 2 ≤ n)
    (g : Set.Icc (0:ℝ) (1/2) → ℝ) (hc : Computes Subtype.val B s g)
    (hrel : ∀ p, |g p / (1 - p.val) ^ n - 1| ≤ 1/2) :
    (log n - log 7680) / (4 * log (3 * (B:ℝ)^2)) ≤ (s:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := restricted_bound hB n (1/2) _ (by norm_num) (by norm_num) le_rfl g hc
    (fun p _ => hrel p)
  have hl := log_cost (s := s) hB hn0 (show (0:ℝ) < 7680 by norm_num) (by linarith only [h])
  have hb := log_base_pos hB
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl]

/-- Absolute tolerance 1/n on [0,1], including inputs where the target vanishes. -/
theorem absolute_lower (hB : 2 ≤ B) (n : ℕ) (hn : 400 ≤ n)
    (g : Set.Icc (0:ℝ) 1 → ℝ) (hc : Computes Subtype.val B s g)
    (habs : ∀ p, |g p - (1 - p.val) ^ n| ≤ 1/(n:ℝ)) :
    (log (log n) - log 15360) / (4 * log (3 * (B:ℝ)^2)) ≤ (s:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have ha : log n / (4 * n) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [log_le_sub_one_of_pos hn0]
  have h := restricted_bound hB n _ _ (by positivity) ha ha.le g hc
    (fun p hp => (absolute_to_relative hn p.val (g p) p.property.1 hp (habs p)).trans (by norm_num))
  have he : n * (log n / (4 * n)) = log n / 4 := by field_simp
  rw [he] at h
  have hl := log_cost (s := s) hB hl0 (show (0:ℝ) < 15360 by norm_num) (by linarith only [h])
  have hb := log_base_pos hB
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl]

end Separation.Power
