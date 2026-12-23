import Separation.Diagonal

/-!
# Relative error with an absolute floor

For the concrete network of `Separation.Stack`, this file proves:

* The restriction p = (b/n)t with b = min(n,log(1/τ)) keeps the reference
  above τ. The convention at τ = 0 is b = n.
* On every coordinate of the restricted cube, a successful approximation
  belongs to the factor-four band of the direct-sum estimate. The reference
  obeys its one-sided logarithmic decay condition with constant b.
* For the existing DAG model, the scalar variation lemma gives an explicit
  lower bound for the paid gates, including for a selected output on the
  diagonal of a multivariate network.
* A separate gate count proves s ≥ H at all floors, even if output indices
  may reuse vertices in the relaxed DAG model.

The last bound is a single-coordinate consequence. The statements about
the cube supply the analytic hypotheses for a direct-sum argument. They do
not assume or assert a rank bound.
-/

noncomputable section
namespace Separation.FloorRestriction

open Real Overview Polynomial
variable {n H l B κ s D : ℕ} {η τ : ℝ}

/-- The floor criterion at one point. -/
def Pass (τ g y : ℝ) : Prop := |g - y| ≤ (1/20) * max y τ

/-- The success band for the reference target in the direct-sum estimate. -/
def Band (f g : ℝ) : Prop := (1/4) * f ≤ g ∧ g ≤ 4 * f

/-- The effective rate of logarithmic decay, including the zero-floor case. -/
def rate (n : ℕ) (τ : ℝ) : ℝ :=
  if τ = 0 then (n : ℝ) else min (n : ℝ) (-log τ)

@[simp] theorem rate_zero (n : ℕ) : rate n 0 = n := by simp [rate]

theorem rate_pos_floor (n : ℕ) (hτ : 0 < τ) :
    rate n τ = min (n : ℝ) (log (1/τ)) := by
  simp [rate, hτ.ne', one_div, log_inv]

theorem rate_bounds (n : ℕ) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    0 ≤ rate n τ ∧ rate n τ ≤ (n : ℝ) := by
  unfold rate
  split
  · exact ⟨Nat.cast_nonneg _, le_rfl⟩
  · exact ⟨le_min (Nat.cast_nonneg _) (neg_nonneg.mpr (log_nonpos hτ hτ')),
      min_le_left _ _⟩

private theorem npos (hn : 2 ≤ n) : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n by omega)

theorem scale_bounds (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    0 ≤ rate n τ / n ∧ rate n τ / n ≤ 1 := by
  obtain ⟨hl, hu⟩ := rate_bounds n hτ hτ'
  exact ⟨div_nonneg hl (npos hn).le, (div_le_one (npos hn)).mpr hu⟩

/-- The restricted input is still in the original compact domain. -/
def point (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (t : J) : J :=
  ⟨rate n τ / n * t.val, mul_nonneg (scale_bounds hn hτ hτ').1 t.property.1,
    (mul_le_of_le_one_left t.property.1 (scale_bounds hn hτ hτ').2).trans t.property.2⟩

@[simp] theorem point_zero (hn : 2 ≤ n) (hτ : 0 ≤ (0:ℝ)) (hτ' : (0:ℝ) ≤ 1)
    (t : J) : point hn hτ hτ' t = t := by
  apply Subtype.ext
  simp [point, (npos hn).ne']

theorem reference_pos (n : ℕ) (p : J) : 0 < F n p :=
  pow_pos (by linarith [p.property.2]) _

/-- An elementary lower bound for log(1-p) on the half interval. -/
theorem log_lower (p : J) : -2 * p.val ≤ log (1-p.val) := by
  have hp : 0 < 1-p.val := by linarith [p.property.2]
  have hu : 1 / (1-p.val) ≤ 1 + 2 * p.val := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)]
  have hh := log_le_sub_one_of_pos (div_pos one_pos hp)
  rw [log_div one_ne_zero hp.ne', log_one] at hh
  linarith

theorem above_floor (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (t : J) :
    τ ≤ F n (point hn hτ hτ' t) := by
  let p := point hn hτ hτ' t
  have hf := reference_pos n p
  rcases hτ.eq_or_lt with hz | ht
  · exact hz.symm.le.trans hf.le
  apply (log_le_log_iff ht hf).mp
  have hb : rate n τ ≤ -log τ := by
    rw [rate, if_neg ht.ne']
    exact min_le_right _ _
  have hscale : (n:ℝ) * p.val = rate n τ * t.val := by
    change (n:ℝ) * (rate n τ / n * t.val) = rate n τ * t.val
    rw [← mul_assoc, mul_div_cancel₀ _ (npos hn).ne']
  change log τ ≤ log ((1-p.val)^n)
  rw [log_pow]
  have ht' := mul_le_mul_of_nonneg_left t.property.2 (rate_bounds n hτ hτ').1
  linarith only [hb, ht', hscale, mul_le_mul_of_nonneg_left (log_lower p) (npos hn).le]

private theorem log_gap {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hx : x ≤ 1) :
    x - y ≤ log x - log y := by
  have hx' := hy.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx')
  rw [log_div hy.ne' hx'.ne'] at h
  have h' : x - y ≤ 1 - y / x := by
    rw [le_sub_comm, div_le_iff₀ hx']
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx)]
  linarith

/-- The one-sided log gap is exactly the hypothesis required on each axis. -/
theorem reference_decay (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (u t : J) (hut : u.val ≤ t.val) :
    rate n τ * (t.val-u.val) ≤
      log (F n (point hn hτ hτ' u)) - log (F n (point hn hτ hτ' t)) := by
  let a := rate n τ / n
  have ha : 0 ≤ a := (scale_bounds hn hτ hτ').1
  have hpos : 0 < 1-a*t.val := by
    have h : a*t.val ≤ 1/2 := (point hn hτ hτ' t).property.2
    linarith
  have h := log_gap hpos (sub_le_sub_left (mul_le_mul_of_nonneg_left hut ha) 1)
    (sub_le_self 1 (mul_nonneg ha u.property.1))
  have hna : (n : ℝ) * a = rate n τ := mul_div_cancel₀ _ (npos hn).ne'
  change rate n τ * (t.val-u.val) ≤ log ((1-a*u.val)^n) - log ((1-a*t.val)^n)
  rw [log_pow, log_pow, ← hna]
  linarith only [mul_le_mul_of_nonneg_left h (npos hn).le]

/-- The lower-bound transfer only needs the original 5% realization theorem. -/
theorem transfer {f y g : ℝ} (hf : 0 < f) (hτ : τ ≤ f)
    (hy : |y / f - 1| ≤ 1/20) (hg : Pass τ g y) :
    |g / f - 1| ≤ 41/400 ∧ Band f g := by
  have hl : 19/20 * f ≤ y := (le_div_iff₀ hf).mp (by linarith [(abs_le.mp hy).1])
  have hu : y ≤ 21/20 * f := (div_le_iff₀ hf).mp (by linarith [(abs_le.mp hy).2])
  have hm : max y τ ≤ 21/20 * f := max_le hu (by linarith)
  have h := abs_le.mp hg
  have hg' : 359/400 * f ≤ g ∧ g ≤ 441/400 * f := by
    constructor <;> linarith [h.1,h.2]
  have hd := (le_div_iff₀ hf).mpr hg'.1
  have hd' := (div_le_iff₀ hf).mpr hg'.2
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    by unfold Band; constructor <;> linarith [hg'.1,hg'.2]⟩

/-- A generic reference or surrogate with the manuscript's 5% guarantee. -/
theorem restricted_transfer {y : J → ℝ} (hn : 2 ≤ n)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hy : Rel y (F n) (1/20))
    (t : J) {g : ℝ} (hg : Pass τ g (y (point hn hτ hτ' t))) :
    |g / F n (point hn hτ hτ' t) - 1| ≤ 41/400 ∧
      Band (F n (point hn hτ hτ' t)) g :=
  transfer (reference_pos n _) (above_floor hn hτ hτ' t) (hy _) hg

theorem exact_reference (n : ℕ) : Rel (F n) (F n) (1/20) := by
  intro t
  rw [div_self (reference_pos n t).ne']
  norm_num

/-- The rescaled cube, with the same linear restriction on every input. -/
def cube (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (x : Inputs H) : Inputs H :=
  fun i => point hn hτ hτ' (x i)

/-- All analytic input and output conditions for the direct-sum estimate.
The output vector g may depend on all input coordinates. -/
theorem cube_conditions (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    {y : J → ℝ} (hy : Rel y (F n) (1/20)) (g : Fin H → Inputs H → ℝ) :
    let f := F n ∘ point hn hτ hτ'
    (∀ t, 0 < f t) ∧
    (∀ u t : J, u.val ≤ t.val → rate n τ * (t.val-u.val) ≤ log (f u) - log (f t)) ∧
    ∀ (x : Inputs H) (i : Fin H),
      Pass τ (g i (cube hn hτ hτ' x)) (y (cube hn hτ hτ' x i)) →
      Band (f (x i)) (g i (cube hn hτ hτ' x)) := by
  exact ⟨fun _ => reference_pos n _, reference_decay hn hτ hτ',
    fun x i hg => (restricted_transfer hn hτ hτ' hy (x i) hg).2⟩

/-- Specialization to the actual network with the prescribed weight matrices. -/
theorem stack_cube (hn : 2 ≤ n) (hη : 0 < η) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (g : Fin H → Inputs H → ℝ)
    (hp : ∀ (x : Inputs H) (i : Fin H), Pass τ (g i x) (S η n (x i))) :
    ∀ (x : Inputs H) (i : Fin H),
      Band (F n (point hn hτ hτ' (x i))) (g i (cube hn hτ hτ' x)) :=
  fun x i => (cube_conditions hn hτ hτ' (realization hη hn).2.1 g).2.2 x i (hp _ _)

/-- Relative accuracy on the original stack also satisfies the unscaled
factor-four test, pointwise, with no floor. -/
theorem uniform_stack_band (hn : 2 ≤ n) (hη : 0 < η) {p : J} {g : ℝ}
    (hg : |g / S η n p - 1| ≤ 1/20) : Band (F n p) g := by
  have hf := reference_pos n p
  have hh := Mixed.transfer ((realization hη hn).2.1 p) hg
  have hl : 359/400 * F n p ≤ g :=
    (le_div_iff₀ hf).mp (by linarith [(abs_le.mp hh).1])
  have hu : g ≤ 441/400 * F n p :=
    (div_le_iff₀ hf).mp (by linarith [(abs_le.mp hh).2])
  unfold Band
  constructor <;> linarith

/-- A quantitative scalar floor lower bound from the existing graph
relation and the variation lemma. The argument uses the original circuit
without adding a positive-cost gate for the change of variable. -/
theorem floor_variation {g y : J → ℝ}
    (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hb : 0 < rate n τ)
    (hy : Rel y (F n) (1/20)) (hd : 1 ≤ D) (h : Relation g D)
    (hg : ∀ p, Pass τ (g p) (y p)) :
    rate n τ ≤ 240 * (D : ℝ)^3 * log (2 * D) := by
  obtain ⟨P,hP,hdeg,he⟩ := h
  let a := rate n τ / n * (1/2)
  have ha : 0 < a := mul_pos (div_pos hb (npos hn)) (by norm_num)
  have ha' : a < 1 := by
    unfold a
    linarith [(scale_bounds hn hτ hτ').2]
  let ψ : Set.Icc (0:ℝ) 1 → J := fun t =>
    ⟨(1/2)*t.val, mul_nonneg (by norm_num) t.property.1,
      mul_le_of_le_one_right (by norm_num) t.property.2⟩
  let φ : Set.Icc (0:ℝ) 1 → J := fun t => point hn hτ hτ' (ψ t)
  have hφ (t : Set.Icc (0:ℝ) 1) : (φ t).val = a*t.val := by
    change rate n τ / n * ((1/2)*t.val) = a*t.val
    rw [← mul_assoc]
  let Q : Fin (D+1) → ℝ[X] := fun j => (P j).comp (C a * X)
  have hQ : Q ≠ 0 := by
    intro hz
    apply hP
    funext j
    exact (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_iff_ne_zero.mpr ha.ne')).mp
      (congrFun hz j)
  have hqdeg (j) : (Q j).natDegree ≤ D := by
    dsimp [Q]
    rw [natDegree_comp, natDegree_C_mul_X _ ha.ne', mul_one]
    exact hdeg j
  have heq (t : Set.Icc (0:ℝ) 1) :
      ∑ j, (Q j).eval t.val * (g ∘ φ) t ^ (j:ℕ) = 0 := by
    simpa only [Q, eval_comp, eval_mul, eval_C, eval_X, Function.comp_apply, hφ] using he (φ t)
  have hf (t : Set.Icc (0:ℝ) 1) : 0 < (1-a*t.val)^n := by
    simpa only [F, hφ] using reference_pos n (φ t)
  have hr (t : Set.Icc (0:ℝ) 1) : |(g ∘ φ) t / (1-a*t.val)^n - 1| ≤ 1/2 := by
    have hp : |g (φ t) / F n (φ t) - 1| ≤ 41/400 :=
      (restricted_transfer hn hτ hτ' hy (ψ t) (hg (φ t))).1
    rw [F, hφ] at hp
    exact hp.trans (by norm_num)
  have ht := Variation.variation hd (fun t => (1-a*t.val)^n) (g ∘ φ)
    (n*a) hf hr (Power.binomial_secant n ha.le ha') Q hQ hqdeg heq
  have hna : (n : ℝ) * a = rate n τ * (1/2) := by
    unfold a
    rw [← mul_assoc, mul_div_cancel₀ _ (npos hn).ne']
  linarith only [ht,hna]

/-- The quantitative bound in the manuscript's weak DAG model. It holds
for each designated output that succeeds uniformly under the floor test. -/
theorem paid_lower {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    {y : J → ℝ} {g : Inputs H → ℝ} {i : Fin H}
    (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hb : 0 < rate n τ)
    (hy : Rel y (F n) (1/20)) (hB : 2 ≤ B) (hl : 0 < l)
    (h : Dag.Run coordinates ρ B κ s W) (hout : g ∈ W)
    (hg : ∀ x : Inputs H, Pass τ (g x) (y (x i))) :
    log (rate n τ) ≤ log 122880 + 4 * s * log ((2:ℝ)^κ * (B:ℝ)^2) := by
  let D := 4 * (2^κ * B^2)^s
  have hbp : 0 < B := by omega
  have hD : 0 < D := by unfold D; positivity
  have hgraph : Relation (g ∘ diagonal H) D := (restrict_output hl h hout).graph hB rfl
  have hm := floor_variation hn hτ hτ' hb hy hD hgraph (fun p => hg (diagonal H p))
  have hd : (0:ℝ) < D := by positivity
  have hu : rate n τ ≤ 480 * (D:ℝ)^4 := by
    calc
      _ ≤ 240 * (D:ℝ)^3 * log (2 * D) := hm
      _ ≤ 240 * (D:ℝ)^3 * (2 * D) :=
        mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
      _ = _ := by ring
  have hlog := log_le_log hb hu
  unfold D at hlog
  push_cast at hlog
  rw [log_mul (by norm_num) (by positivity), log_pow, log_mul (by norm_num) (by positivity),
      log_pow] at hlog
  rw [show (122880:ℝ) = 480 * 4^4 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  push_cast at hlog ⊢
  linarith

/-- In particular the paid-gate estimate applies to the exact scalar
network in each output position of the original Transformer. -/
theorem stack_paid_lower {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    {g : Fin H → Inputs H → ℝ}
    (hn : 2 ≤ n) (hη : 0 < η) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hb : 0 < rate n τ)
    (hB : 2 ≤ B) (hH : 0 < H) (hl : 0 < l)
    (h : Dag.Run coordinates ρ B κ s W) (hout : ∀ i, g i ∈ W)
    (hg : ∀ x i, Pass τ (g i x) (S η n (x i))) :
    log (rate n τ) ≤ log 122880 + 4 * s * log ((2:ℝ)^κ * (B:ℝ)^2) := by
  let i : Fin H := ⟨0,hH⟩
  exact paid_lower (i := i) hn hτ hτ' hb (realization hη hn).2.1 hB hl h
    (hout i) (fun x => hg x i)

/-- At any input, values strictly between 1/2 and 1 must have been
produced at paid vertices, so their distinct wires form a set of size at most s. -/
theorem paid_values {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    (h : Dag.Run coordinates ρ B κ s W) (x : Inputs H) :
    ∃ T : Finset (Inputs H → ℝ), T.card ≤ s ∧
      ∀ v ∈ W, 1/2 < v x → v x < 1 → v ∈ T := by
  classical
  induction h with
  | input =>
    refine ⟨∅,by simp,?_⟩
    intro v hv hl _
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ((x (ρ i)).property.2.not_gt hl).elim
  | test p f _ ih =>
    obtain ⟨T,hT,hh⟩ := ih
    refine ⟨T,hT,?_⟩
    intro v hv hl hu
    rcases List.mem_cons.mp hv with rfl | hv
    · unfold Mixed.wire at hl hu
      split at hl
      · rename_i hbit
        rw [if_pos hbit] at hu
        exact (lt_irrefl _ hu).elim
      · norm_num at hl
    · exact hh _ hv hl hu
  | paid p f _ _ _ ih =>
    obtain ⟨T,hT,hh⟩ := ih
    refine ⟨insert (f ∘ p.args) T,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT),?_⟩
    intro v hv hl hu
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hh _ hv hl hu)

/-- A common input at which the reference is exactly 2/3. -/
theorem reference_middle (hn : 2 ≤ n) : ∃ t : J, F n t = 2/3 := by
  have hc : Continuous (fun t : ℝ => (1-t)^n) :=
    (continuous_const.sub continuous_id).pow n
  have hb : (1-(1:ℝ)/2)^n ≤ (1-(1:ℝ)/2)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have ht : (2:ℝ)/3 ∈ Set.Icc ((1-(1:ℝ)/2)^n) ((1-(0:ℝ))^n) :=
    ⟨hb.trans (by norm_num), by norm_num⟩
  obtain ⟨t,hmem,he⟩ :=
    intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2) hc.continuousOn ht
  exact ⟨⟨t,hmem⟩,he⟩

private theorem pass_interval {y f g : ℝ} (hτ' : τ ≤ 1) (hf : 0 < f) (hf' : f ≤ 1)
    (hy : |y/f-1| ≤ 1/20) (hp : Pass τ g y) :
    (19/20)*f - 21/400 ≤ g ∧ g ≤ (21/20)*f + 21/400 := by
  have hl : 19/20 * f ≤ y := (le_div_iff₀ hf).mp (by linarith [(abs_le.mp hy).1])
  have hu : y ≤ 21/20 * f := (div_le_iff₀ hf).mp (by linarith [(abs_le.mp hy).2])
  have hm : max y τ ≤ 21/20 := max_le (by linarith) (by linarith)
  obtain ⟨hg,hg'⟩ := abs_le.mp hp
  constructor <;> linarith

/-- Every coordinate forces its own paid value, even for a floor of one.
This holds for the binomial reference and the network alike. -/
theorem paid_at_least_outputs {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    {y : J → ℝ} {g : Fin H → Inputs H → ℝ}
    (hn : 2 ≤ n) (hτ' : τ ≤ 1) (hy : Rel y (F n) (1/20))
    (h : Dag.Run coordinates ρ B κ s W) (hout : ∀ i, g i ∈ W)
    (hg : ∀ x i, Pass τ (g i x) (y (x i))) : H ≤ s := by
  classical
  obtain ⟨t,ht⟩ := reference_middle hn
  let z : J := ⟨0, le_rfl, by norm_num⟩
  have hz : F n z = 1 := by simp [F,z]
  have middle (x : Inputs H) (i : Fin H) (hi : x i = t) :
      1/2 < g i x ∧ g i x < 4/5 := by
    have hp := hg x i
    rw [hi] at hp
    have hmid := pass_interval hτ' (reference_pos n t) (by rw [ht]; norm_num) (hy t) hp
    rw [ht] at hmid
    constructor <;> linarith [hmid.1,hmid.2]
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    let x : Inputs H := fun k => if k = i then t else z
    have hi : x i = t := by simp [x]
    have hj : x j = z := by simp [x, Ne.symm hne]
    have hp := hg x j
    rw [hj] at hp
    have hlarge := pass_interval hτ' (reference_pos n z) (by rw [hz]) (hy z) hp
    rw [hz] at hlarge
    have hsmall := (middle x i hi).2
    rw [hij] at hsmall
    linarith [hlarge.1]
  obtain ⟨T,hT,hw⟩ := paid_values h (diagonal H t)
  have hs : Finset.univ.image g ⊆ T := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hl,hu⟩ := middle (diagonal H t) i rfl
    exact hw _ (hout i) hl (by linarith)
  have hc := (Finset.card_le_card hs).trans hT
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
  exact hc

/-- Every input must be read. Changing an absent input from zero to the
middle reference value could not change its output. -/
theorem lift_surjective {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    {y : J → ℝ} {g : Fin H → Inputs H → ℝ}
    (hn : 2 ≤ n) (hτ' : τ ≤ 1) (hy : Rel y (F n) (1/20))
    (h : Dag.Run coordinates ρ B κ s W) (hout : ∀ i, g i ∈ W)
    (hg : ∀ x i, Pass τ (g i x) (y (x i))) : Function.Surjective ρ := by
  intro i
  by_contra hmiss
  obtain ⟨t,ht⟩ := reference_middle hn
  let z : J := ⟨0, le_rfl, by norm_num⟩
  have hz : F n z = 1 := by simp [F,z]
  let x : Inputs H := fun k => if k = i then t else z
  have hi : x i = t := by simp [x]
  have he (k : Fin l) : coordinates x (ρ k) = coordinates (diagonal H z) (ρ k) := by
    have hk : ρ k ≠ i := fun eq => hmiss ⟨k,eq⟩
    simp [coordinates, x, hk, diagonal]
  have heq := h.factors x (diagonal H z) he _ (hout i)
  have hp := hg x i
  rw [hi] at hp
  have hmid := pass_interval hτ' (reference_pos n t) (by rw [ht]; norm_num) (hy t) hp
  have hlarge := pass_interval hτ' (reference_pos n z) (by rw [hz]) (hy z)
    (hg (diagonal H z) i)
  rw [ht,heq] at hmid
  rw [hz] at hlarge
  linarith [hmid.2,hlarge.1]

/-- A lower bound that remains nontrivial even at the largest floor. -/
theorem total_lower {ρ : Channel.Lift H l} {W : Dag.Values (Inputs H)}
    {y : J → ℝ} {g : Fin H → Inputs H → ℝ}
    (hn : 2 ≤ n) (hτ' : τ ≤ 1) (hy : Rel y (F n) (1/20))
    (h : Dag.Run coordinates ρ B κ s W) (hout : ∀ i, g i ∈ W)
    (hg : ∀ x i, Pass τ (g i x) (y (x i))) : 2 * H ≤ Channel.cost ρ s := by
  have hs := paid_at_least_outputs hn hτ' hy h hout hg
  have hl := Fintype.card_le_of_surjective ρ (lift_surjective hn hτ' hy h hout hg)
  rw [Fintype.card_fin, Fintype.card_fin] at hl
  rw [Channel.cost_eq]
  omega

end Separation.FloorRestriction
