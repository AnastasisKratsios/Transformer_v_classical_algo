import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset Polynomial Real
noncomputable section
namespace Separation.Variation

/-- Delete at most one minimizer at each step of polynomial division.
    No continuity or measurability of the approximant is required. -/
theorem polynomial_control {ι : Type} [DecidableEq ι] {N : ℝ} (hN : 0 < N)
    (x : ι → ℝ) (sep : ∀ i j, i ≠ j → 1 ≤ N * |x i - x j|)
    (diam : ∀ i j, |x i - x j| ≤ 1) (D : ℕ) (p : ℝ[X])
    (hd : p.natDegree ≤ D) (S : Finset ι) :
    ∃ bad : Finset ι, bad.card ≤ D ∧
      ∀ i ∈ S, i ∉ bad → p ≠ 0 → p.eval (x i) ≠ 0 ∧
        ∀ j ∈ S, |p.eval (x j)| ≤ (1 + 2*N)^D * |p.eval (x i)| := by
  induction D generalizing p S with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
    simp only [ne_eq, C_eq_zero, eval_C, pow_zero, one_mul]
    exact fun _ _ _ h => ⟨h, fun _ _ => le_rfl⟩
  | succ D ih =>
    by_cases hc : p.natDegree = 0
    · refine ⟨∅, by simp, ?_⟩
      rw [eq_C_of_natDegree_eq_zero hc]
      simp only [ne_eq, C_eq_zero, eval_C]
      intro i _ _ h
      exact ⟨h, fun j _ => le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith))⟩
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun i => |p.eval (x i)|) hS
      let q := p /ₘ (X - C (x a))
      have he : C (p.eval (x a)) + (X - C (x a)) * q = p := by
        rw [← modByMonic_X_sub_C_eq_C_eval]
        exact modByMonic_add_div p (monic_X_sub_C _)
      have hq : q ≠ 0 := by
        intro h
        rw [h, mul_zero, add_zero] at he
        exact hc (by rw [← he, natDegree_C])
      have hqd : q.natDegree ≤ D := by
        dsimp [q]
        rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
        omega
      have ev (i : ι) : (x i - x a)*q.eval (x i) = p.eval (x i) - p.eval (x a) := by
        have h := congrArg (Polynomial.eval (x i)) he
        simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at h
        linarith
      obtain ⟨bad,hcard,hgood⟩ := ih q hqd (S.erase a)
      refine ⟨insert a bad, (card_insert_le a bad).trans (Nat.add_le_add_right hcard 1), ?_⟩
      intro i hi hnot _
      simp only [mem_insert, not_or] at hnot
      obtain ⟨hne, hbound⟩ := hgood i (mem_erase.mpr ⟨hnot.1,hi⟩) hnot.2 hq
      have qi : |q.eval (x i)| ≤ 2*N * |p.eval (x i)| := by
        calc
          _ ≤ N * |x i - x a| * |q.eval (x i)| :=
            le_mul_of_one_le_left (abs_nonneg _) (sep i a hnot.1)
          _ = N * |p.eval (x i) - p.eval (x a)| := by rw [mul_assoc, ← abs_mul, ev]
          _ ≤ N * (|p.eval (x i)| + |p.eval (x a)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) hN.le
          _ ≤ _ := by nlinarith [hmin i hi]
      have hpos : 0 < |p.eval (x i)| := by
        by_contra! hn
        exact (not_lt_of_ge (qi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)))
          (abs_pos.mpr hne)
      refine ⟨abs_pos.mp hpos, ?_⟩
      intro j hj
      by_cases hja : j = a
      · subst j
        exact (hmin i hi).trans (le_mul_of_one_le_left hpos.le (one_le_pow₀ (by linarith)))
      have hdif : |p.eval (x j) - p.eval (x a)| ≤ (1+2*N)^D * (2*N * |p.eval (x i)|) := by
        rw [← ev, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (diam j a)).trans
          ((hbound j (mem_erase.mpr ⟨hja,hj⟩)).trans (mul_le_mul_of_nonneg_left qi (by positivity)))
      have hab := abs_add_le (p.eval (x j) - p.eval (x a)) (p.eval (x a))
      rw [sub_add_cancel] at hab
      have hb : |p.eval (x a)| ≤ (1+2*N)^D * |p.eval (x i)| :=
        (hmin i hi).trans (le_mul_of_one_le_left hpos.le (one_le_pow₀ (by linarith)))
      rw [pow_succ]
      linarith
    · exact ⟨∅, by simp, fun i hi => (hS ⟨i,hi⟩).elim⟩


/-- Among cancelling terms there are two nonzero terms comparable within
    the number of other summands. -/
theorem cancellation {D : ℕ} (hD : 1 ≤ D) (w : Fin (D+1) → ℝ)
    (hs : ∑ j, w j = 0) (hn : ∃ j, w j ≠ 0) :
    ∃ a b, a ≠ b ∧ w a ≠ 0 ∧ w b ≠ 0 ∧ |w b| ≤ |w a| ∧ |w a| ≤ D * |w b| := by
  obtain ⟨a,ha,hmax⟩ := univ.exists_max_image (fun j => |w j|) univ_nonempty
  obtain ⟨j,hj⟩ := hn
  have hA := (abs_pos.mpr hj).trans_le (hmax j (mem_univ j))
  have hc : (univ.erase a).card = D := by simp
  obtain ⟨b,hb,hbmax⟩ := (univ.erase a).exists_max_image (fun j => |w j|)
    (card_pos.mp (hc.symm ▸ hD : 0 < (univ.erase a).card))
  have hB : |w a| ≤ D * |w b| := by
    calc
      _ = |∑ i ∈ univ.erase a, w i| := by rw [sum_erase_eq_sub ha, hs, zero_sub, abs_neg]
      _ ≤ ∑ i ∈ univ.erase a, |w i| := abs_sum_le_sum_abs _ _
      _ ≤ (univ.erase a).card • |w b| := sum_le_card_nsmul _ _ _ hbmax
      _ = _ := by rw [hc, nsmul_eq_mul]
  refine ⟨a,b,(mem_erase.mp hb).1.symm,abs_pos.mp hA,?_,hmax b (mem_univ b),hB⟩
  intro h
  rw [h,abs_zero,mul_zero] at hB
  exact (not_le.mpr hA) hB

theorem log_close {f g : ℝ} (hf : 0 < f) (h : |g / f - 1| ≤ 1/20) :
    0 < g ∧ |log g - log f| ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hl' : 1/2 ≤ g/f := by linarith
  have hg : 0 < g := (div_pos_iff_of_pos_right hf).mp (by linarith)
  have hu' : f/g ≤ 2 := by
    rw [div_le_iff₀ hg]
    linarith [(le_div_iff₀ hf).mp hl']
  refine ⟨hg, abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · rw [← Real.log_div hg.ne' hf.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hg hf)]
  · rw [← Real.log_div hf.ne' hg.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hf hg)]


private theorem log_ratio {D : ℕ} {a b : Fin (D+1)} {p q g : ℝ}
    (hd : 1 ≤ D) (hg : 0 < g)
    (h : p * g ^ (a:ℕ) ≠ 0 ∧ q * g ^ (b:ℕ) ≠ 0 ∧
      |q * g ^ (b:ℕ)| ≤ |p * g ^ (a:ℕ)| ∧
      |p * g ^ (a:ℕ)| ≤ D * |q * g ^ (b:ℕ)|) :
    let z := log p - log q + ((a.val:ℝ) - b.val)*log g
    0 ≤ z ∧ z ≤ log D := by
  obtain ⟨ha,hb,hle,hub⟩ := h
  have hl := log_le_log (abs_pos.mpr hb) hle
  have hu := log_le_log (abs_pos.mpr ha) hub
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  rw [Real.log_mul hd'.ne' (abs_pos.mpr hb).ne'] at hu
  rw [Real.log_abs, Real.log_abs,
    Real.log_mul (left_ne_zero_of_mul hb) (pow_ne_zero _ hg.ne'),
    Real.log_mul (left_ne_zero_of_mul ha) (pow_ne_zero _ hg.ne'),
    Real.log_pow, Real.log_pow] at hl
  rw [Real.log_abs, Real.log_abs,
    Real.log_mul (left_ne_zero_of_mul ha) (pow_ne_zero _ hg.ne'),
    Real.log_mul (left_ne_zero_of_mul hb) (pow_ne_zero _ hg.ne'),
    Real.log_pow, Real.log_pow] at hu
  dsimp
  constructor <;> linarith

private theorem log_ratio_bound {D : ℕ} {K u v : ℝ} (hk : 0 < K)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : |u| ≤ K^D * |v|) :
    log u - log v ≤ D * log K := by
  have hh := Real.log_le_log (abs_pos.mpr hu) h
  rw [Real.log_mul (pow_ne_zero _ hk.ne') (abs_pos.mpr hv).ne',
      Real.log_pow,Real.log_abs,Real.log_abs] at hh
  linarith

private theorem pair_bound {a b : ℕ} {A B C E G H T L : ℝ} (hab : a ≠ b)
    (hu : 0 ≤ A - B + ((a:ℝ) - b)*G ∧ A - B + ((a:ℝ) - b)*G ≤ L)
    (hv : 0 ≤ C - E + ((a:ℝ) - b)*H ∧ C - E + ((a:ℝ) - b)*H ≤ L)
    (hac : |A-C| ≤ T) (hbe : |B-E| ≤ T) :
    |G-H| ≤ L + 2*T := by
  have hab' : 1 ≤ |(a:ℝ)-b| := by
    rcases lt_or_gt_of_ne hab with h|h
    · have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast h
      linarith [neg_le_abs ((a:ℝ)-b)]
    · have hh : (b:ℝ)+1 ≤ a := by exact_mod_cast h
      linarith [le_abs_self ((a:ℝ)-b)]
  refine (le_mul_of_one_le_left (abs_nonneg (G-H)) hab').trans ?_
  rw [← abs_mul]
  rw [abs_le] at hac hbe ⊢
  constructor <;> linarith


/-- Finite-sample form of the variation bound. -/
theorem sample_bound {D N : ℕ} (hd : 1 ≤ D)
    (hc : (D+1)*(D+1) + (D+1)*D ≤ N) (hn : 0 < N)
    (x g f : Fin (N+1) → ℝ) (sep : ∀ i j, i ≠ j → 1 ≤ N * |x i - x j|)
    (diam : ∀ i j, |x i - x j| ≤ 1)
    (p : Fin (D+1) → ℝ[X]) (hp : p ≠ 0) (hdeg : ∀ j, (p j).natDegree ≤ D)
    (he : ∀ i, ∑ j, (p j).eval (x i) * g i ^ (j:ℕ) = 0)
    (hf : ∀ i, 0 < f i) (hrel : ∀ i, |g i / f i - 1| ≤ 1/20) :
    ∃ i j, i ≠ j ∧ |log (f i) - log (f j)| ≤ 2 + log D + 2*D*log (1+2*(N:ℝ)) := by
  classical
  have hn' : 0 < (N:ℝ) := by positivity
  choose bad hcard hgood using fun j =>
    polynomial_control hn' x sep diam D (p j) (hdeg j) univ
  let B := univ.biUnion bad
  let S := univ \ B
  have hB : B.card ≤ (D+1)*D := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul univ (fun j => (bad j).card) D (fun j _ => hcard j)
  have hS : (univ : Finset (Fin (D+1) × Fin (D+1))).card < S.card := by
    have h := card_le_card_sdiff_add_card (s := (univ : Finset (Fin (N+1)))) (t := B)
    change (univ : Finset (Fin (N+1))).card ≤ S.card + B.card at h
    simp only [card_univ,Fintype.card_fin,Fintype.card_prod] at h ⊢
    omega
  have good (i) (hi : i ∈ S) (a) (ha : p a ≠ 0) :=
    hgood a i (mem_univ _) (fun h => (mem_sdiff.mp hi).2
      (mem_biUnion.mpr ⟨a,mem_univ _,h⟩)) ha
  have close (i) := log_close (hf i) (hrel i)
  let w := fun i (j : Fin (D+1)) => (p j).eval (x i) * g i ^ (j:ℕ)
  have hw (i) (hi : i ∈ S) : ∃ j, w i j ≠ 0 := by
    by_contra! h
    apply hp
    funext j
    by_contra hne
    exact mul_ne_zero (good i hi j hne).1 (pow_ne_zero j.val (close i).1.ne') (h j)
  have pair (i) (hi : i ∈ S) :
      ∃ z : Fin (D+1) × Fin (D+1), z.1 ≠ z.2 ∧ w i z.1 ≠ 0 ∧ w i z.2 ≠ 0 ∧
        |w i z.2| ≤ |w i z.1| ∧ |w i z.1| ≤ D * |w i z.2| := by
    obtain ⟨a,b,hab⟩ := cancellation hd (w i) (he i) (hw i hi)
    exact ⟨(a,b),hab⟩
  choose! z hz using pair
  obtain ⟨i,hi,j,hj,hij,hz'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hS
    (f := z) (fun k _ => mem_univ _)
  refine ⟨i,j,hij,?_⟩
  have hzi := hz i hi
  rw [hz'] at hzi
  have hzj := hz j hj
  have bound (a) (ha : w i a ≠ 0) :
      |log ((p a).eval (x i)) - log ((p a).eval (x j))| ≤ D*log (1+2*(N:ℝ)) := by
    have hnz : p a ≠ 0 := by
      intro h
      apply ha
      simp [w,h]
    obtain ⟨h1,b1⟩ := good i hi a hnz
    obtain ⟨h2,b2⟩ := good j hj a hnz
    exact abs_sub_le_iff.mpr
      ⟨log_ratio_bound (by positivity) h1 h2 (b2 i (mem_univ _)),
       log_ratio_bound (by positivity) h2 h1 (b1 j (mem_univ _))⟩
  have h1 := log_ratio (a := (z j).1) (b := (z j).2) hd (close i).1 hzi.2
  have h2 := log_ratio (a := (z j).1) (b := (z j).2) hd (close j).1 hzj.2
  have h3 := pair_bound (show (z j).1.val ≠ (z j).2.val from
    fun h => hzj.1 (Fin.ext h)) h1 h2 (bound _ hzi.2.1) (bound _ hzi.2.2.1)
  have h4 := (close i).2
  rw [abs_sub_comm] at h4
  linarith [abs_sub_le (log (f i)) (log (g i)) (log (f j)),
    abs_sub_le (log (g i)) (log (g j)) (log (f j)), (close j).2]


/-- The explicit bound is at most 120 D³ log(2D). -/
theorem variation {D : ℕ} (hd : 1 ≤ D)
    (f g : Set.Icc (0:ℝ) 1 → ℝ) (H : ℝ)
    (hf : ∀ t, 0 < f t) (hrel : ∀ t, |g t / f t - 1| ≤ 1/20)
    (hsec : ∀ t u, H * |t.val-u.val| ≤ |log (f t) - log (f u)|)
    (p : Fin (D+1) → ℝ[X]) (hp : p ≠ 0) (hdeg : ∀ j, (p j).natDegree ≤ D)
    (he : ∀ t, ∑ j, (p j).eval t.val * g t ^ (j:ℕ) = 0) :
    H ≤ 120 * D^3 * log (2*(D:ℝ)) := by
  let N := 2*(D+1)^2
  have hn : 0 < N := by unfold N; positivity
  have hn' : 0 < (N:ℝ) := by positivity
  let x : Fin (N+1) → Set.Icc (0:ℝ) 1 := fun i =>
    ⟨(i.val:ℝ)/N, div_nonneg (by positivity) hn'.le, (div_le_one hn').mpr
      (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩
  have sep (i j : Fin (N+1)) (h : i ≠ j) :
      1 ≤ (N:ℝ) * |(x i).val - (x j).val| := by
    change 1 ≤ (N:ℝ) * |(i.val:ℝ) / N - (j.val:ℝ) / N|
    rw [← sub_div, abs_div, abs_of_pos hn', mul_div_cancel₀ _ hn'.ne']
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h (Fin.ext e)) with hl|hl
    · have hlt : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hl
      linarith [neg_le_abs ((i.val:ℝ)-j.val)]
    · have hlt : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hl
      linarith [le_abs_self ((i.val:ℝ)-j.val)]
  have diam (i j : Fin (N+1)) : |(x i).val - (x j).val| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(x i).property.1,(x i).property.2,(x j).property.1,(x j).property.2]
  have hc : (D+1)*(D+1) + (D+1)*D ≤ N := by unfold N; nlinarith
  obtain ⟨i,j,hij,hij'⟩ := sample_bound hd hc hn (fun i => (x i).val)
    (fun i => g (x i)) (fun i => f (x i)) sep diam p hp hdeg (fun i => he (x i))
    (fun i => hf (x i)) (fun i => hrel (x i))
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hlog : 1/2 ≤ log (2*(D:ℝ)) := by
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ from by norm_num)
    rw [Real.log_inv] at h2
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*D by linarith)]
  have hN : (N:ℝ) ≤ 8 * (D:ℝ)^2 := by unfold N; push_cast; nlinarith
  have hk : 1+2*(N:ℝ) ≤ (2*(D:ℝ))^5 := by
    have hpow := pow_le_pow_right₀ hd' (by decide : 2 ≤ 5)
    nlinarith [one_le_pow₀ hd' (n:=2)]
  have hl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hl
  push_cast at hl
  have hld := Real.log_le_log (by linarith : (0:ℝ)<D) (by linarith : (D:ℝ) ≤ 2*D)
  have hu : 2 + log D + 2*D*log (1+2*(N:ℝ)) ≤ 15 * D * log (2*(D:ℝ)) := by
    have hdl : log (2*(D:ℝ)) ≤ D * log (2*(D:ℝ)) :=
      le_mul_of_one_le_left (by linarith) hd'
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) D)]
  rcases le_or_gt H 0 with h|h
  · exact h.trans (mul_nonneg (by positivity) (by linarith))
  calc
    H ≤ H * (N * |(x i).val - (x j).val|) := le_mul_of_one_le_right h.le (sep i j hij)
    _ = N * (H * |(x i).val - (x j).val|) := by ring
    _ ≤ N * (15 * D * log (2*(D:ℝ))) :=
      mul_le_mul_of_nonneg_left ((hsec _ _).trans (hij'.trans hu)) hn'.le
    _ ≤ (8 * (D:ℝ)^2) * (15 * D * log (2*(D:ℝ))) :=
      mul_le_mul_of_nonneg_right hN (mul_nonneg (by positivity) (by linarith))
    _ = _ := by ring

end Separation.Variation
