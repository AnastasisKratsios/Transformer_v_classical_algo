import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-grid direct sums

For a successful row, let V be the normalized square evaluation matrix restricted
to the successful nodes.  The projection argument below needs no independence of
the entries of V, and no regularity assumptions on the set of successful nodes.

The hypotheses about the evaluation space and the one-coordinate features are
explicit. In particular the arguments constructing a small spanning family from
the circuit equations, choosing an orthonormal basis of the evaluation space,
and deriving the cardinal-polynomial estimates are separate mathematical steps.
-/
noncomputable section
namespace Separation.DirectSum
open Real Finset

/-- Budget for routing, sign and radical cases in the binary gate dictionary.
Each sign witness is charged to one radical and to one nonradical operation. -/
theorem binary_degree_budget {a t R M s : ℕ}
    (htR : t ≤ R) (htM : t ≤ M) (hpaid : a + R + M ≤ s) :
    2^a * (2^(t+R+M) * 3^(s-a-R-M)) ≤ 3^s := by
  have hpair : (2:ℕ)^(t+R+M) ≤ 3^(R+M) := by
    let k := R + M - 2*t
    have h1 : t + R + M = 3*t + k := by unfold k; omega
    have h2 : R + M = 2*t + k := by unfold k; omega
    rw [h1, h2, pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) t)
      (Nat.pow_le_pow_left (by decide) k)
  calc
    _ ≤ 3^a * (3^(R+M) * 3^(s-a-R-M)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) a)
        (Nat.mul_le_mul_right _ hpair)
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

/-- At distance d the suppression of the selected power dominates
the Lagrange growth, uniformly in the number of groups. -/
theorem feature_suppression {b r : ℝ} (hr : 0 < r) (hb : 32*r^2 ≤ b) (d : ℕ) :
    (4 * exp (-(b/(8*r))))^d * exp ((d:ℝ)*(4*(r-1))) ≤ (1/8:ℝ)^d := by
  have he : 4 * exp (-4) ≤ (1:ℝ)/8 := by
    have h₁ : (5:ℝ)/2 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) h₁ 4
    have h₃ : exp 4 = exp 1 ^ 4 := by simpa using exp_nat_mul 1 4
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hd : 4*r ≤ b/(8*r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [exp_nat_mul, ← mul_pow, mul_assoc, ← exp_add]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  linarith

/-- Account for at most two other groups at each nonzero distance. -/
theorem two_sided_geometric (n : ℕ) :
    2 * (∑ i ∈ range n, (1/8:ℝ)^(i+1)) ≤ 1 := by
  have hs : (∑ i ∈ range n, (1/8:ℝ)^(i+1)) = (1 - (1/8:ℝ)^n)/7 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [hs]
  linarith [show 0 ≤ (1/8:ℝ)^n by positivity]

/-- A finite row with diagonal one and at most one unit of total absolute
off-diagonal mass has squared Euclidean norm at most two. -/
theorem one_coordinate_energy {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → ℝ) (b : β) (hb : v b = 1)
    (hsmall : ∑ j ∈ univ.erase b, |v j| ≤ 1) :
    ∑ j, (v j)^2 ≤ 2 := by
  have hle : ∑ j ∈ univ.erase b, (v j)^2 ≤ ∑ j ∈ univ.erase b, |v j| := by
    apply sum_le_sum
    intro j hj
    have hj' : |v j| ≤ 1 :=
      (single_le_sum (f := fun k => |v k|) (fun k _ => abs_nonneg _) hj).trans hsmall
    nlinarith [abs_nonneg (v j), sq_abs (v j)]
  rw [← add_sum_erase univ (fun j => (v j)^2) (mem_univ b), hb]
  linarith

/-- A row is a product of h finite vectors. Each factor has energy at
most two. We retain the actual finite index types instead of picking
a flattening convention for long Cartesian products. -/
inductive TensorRow : (α : Type) → Fintype α → ℕ → (α → ℝ) → Prop
  | unit : TensorRow Unit inferInstance 0 (fun _ => 1)
  | step {α β : Type} [Fintype α] [fb : Fintype β] {h : ℕ} (v : α → ℝ) (w : β → ℝ)
      (hv : ∑ j, (v j)^2 ≤ 2) (hw : TensorRow β fb h w) :
      TensorRow (α × β) inferInstance (h+1) (fun j => v j.1 * w j.2)

/-- Energy tensorizes even when each factor depends on the entire row. -/
theorem tensor_energy {β : Type} [fb : Fintype β] {h : ℕ} {w : β → ℝ}
    (hw : TensorRow β fb h w) : ∑ j, (w j)^2 ≤ (2:ℝ)^h := by
  induction hw with
  | unit => simp
  | step v w hv _ ih =>
    rw [Fintype.sum_prod_type]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [pow_succ']
    exact mul_le_mul hv ih (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)

/-- Keep only columns indexed by successful nodes. -/
theorem restricted_energy {α β : Type} [Fintype α] [fb : Fintype β]
    {h : ℕ} (e : α ↪ β) {w : β → ℝ}
    (hw : TensorRow β fb h w) :
    ∑ j, (w (e j))^2 ≤ (2:ℝ)^h := by
  calc
    _ = ∑ k ∈ univ.map e, (w k)^2 := by rw [sum_map]
    _ ≤ ∑ k, (w k)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := tensor_energy hw

/-- The diagonal bound from a projection certificate. For an orthogonal
projection P onto the row space, the first two conditions are respectively
the diagonal entries of V P = V and P² = P, using symmetry. -/
theorem projection_count {α : Type*} [Fintype α] (V P : α → α → ℝ)
    {C R : ℝ} (hc : 0 < C)
    (hfix : ∀ i, ∑ j, V i j * P i j = 1)
    (hproj : ∀ i, ∑ j, (P i j)^2 = P i i)
    (hrow : ∀ i, ∑ j, (V i j)^2 ≤ C)
    (htrace : ∑ i, P i i ≤ R) :
    (Fintype.card α : ℝ) ≤ C * R := by
  have diag (i : α) : 1 ≤ C * P i i := by
    have aux : ∑ j, 2*C*(V i j * P i j) ≤
        ∑ j, ((V i j)^2 + C^2 * (P i j)^2) := by
      apply sum_le_sum
      intro j _
      nlinarith [sq_nonneg (V i j - C * P i j)]
    rw [← mul_sum, hfix i, sum_add_distrib, ← mul_sum, hproj i] at aux
    apply le_of_mul_le_mul_left _ hc
    nlinarith [hrow i]
  calc
    _ = ∑ _i : α, (1:ℝ) := by simp
    _ ≤ ∑ i, C * P i i := sum_le_sum (fun i _ => diag i)
    _ = C * ∑ i, P i i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left htrace hc.le

/-- Rows B k of a finite orthonormal basis in ordinary coordinates. -/
def OrthoRows {α κ : Type} [Fintype α] [DecidableEq κ] (B : κ → α → ℝ) : Prop :=
  ∀ k l, ∑ j, B k j * B l j = if k = l then (1:ℝ) else 0

def rowProjection {α κ : Type} [Fintype κ] (B : κ → α → ℝ)
    (i j : α) : ℝ := ∑ k, B k i * B k j

/-- Compute the coordinates of a row in the spanning space by inner products. -/
theorem basis_coordinate {α κ : Type} [Fintype α] [Fintype κ] [DecidableEq κ]
    (B : κ → α → ℝ) (ho : OrthoRows B)
    (v : α → ℝ) (c : κ → ℝ) (hv : ∀ j, v j = ∑ k, c k * B k j) (k : κ) :
    ∑ j, v j * B k j = c k := by
  calc
    _ = ∑ j, ∑ l, c l * (B l j * B k j) := by
      apply sum_congr rfl
      intro j _
      rw [hv j, sum_mul]
      simp only [mul_assoc]
    _ = ∑ l, c l * (∑ j, B l j * B k j) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      unfold OrthoRows at ho
      simp_rw [ho]
      simp

/-- Rows in the span are fixed by the projection. -/
theorem projection_fixes_span {α κ : Type} [Fintype α] [Fintype κ] [DecidableEq κ]
    (B : κ → α → ℝ) (ho : OrthoRows B)
    (v : α → ℝ) (c : κ → ℝ) (hv : ∀ j, v j = ∑ k, c k * B k j) (i : α) :
    ∑ j, v j * rowProjection B i j = v i := by
  unfold rowProjection
  simp only [mul_sum]
  rw [sum_comm, hv i]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ j, v j * B k j * B k i := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← sum_mul, basis_coordinate B ho v c hv k]

/-- A matrix with diagonal one and row energies bounded by C needs at
least (number of rows)/C orthonormal directions in any spanning space. -/
theorem orthogonal_rank_bound {α κ : Type} [Fintype α] [Fintype κ] [DecidableEq κ]
    (V : α → α → ℝ) (B : κ → α → ℝ) (c : α → κ → ℝ)
    (ho : OrthoRows B)
    (hspan : ∀ i j, V i j = ∑ k, c i k * B k j)
    (hdiag : ∀ i, V i i = 1)
    {C : ℝ} (hc : 0 < C) (hrow : ∀ i, ∑ j, (V i j)^2 ≤ C) :
    (Fintype.card α : ℝ) ≤ C * (Fintype.card κ : ℝ) := by
  have fixrow (i : α) : ∑ j, V i j * rowProjection B i j = 1 :=
    (projection_fixes_span B ho (V i) (c i) (hspan i) i).trans (hdiag i)
  have square (i : α) : ∑ j, (rowProjection B i j)^2 = rowProjection B i i := by
    simp only [sq]
    exact projection_fixes_span B ho (rowProjection B i) (fun k => B k i)
      (fun _ => rfl) i
  have trace : ∑ i, rowProjection B i i = (Fintype.card κ : ℝ) := by
    unfold rowProjection
    rw [sum_comm]
    unfold OrthoRows at ho
    simp_rw [ho]
    simp
  exact projection_count V (rowProjection B) hc fixrow square hrow trace.le

/-- Convert the monomial dimension bound into the rank factor in the
direct-sum estimate. This uses the single h-th term of exp(h). -/
theorem monomial_count {h D : ℕ} {r : ℝ} (hr : 0 < r)
    (hdegree : (D:ℝ) ≤ 2 * r * h) :
    (D.choose h : ℝ) ≤ (2 * exp 1 * r)^h := by
  have hf : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  calc
    _ ≤ (D:ℝ)^h / h.factorial := Nat.choose_le_pow_div h D
    _ ≤ (2*r*h)^h / h.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdegree h) hf.le
    _ = (2*r)^h * ((h:ℝ)^h / h.factorial) := by rw [mul_pow, mul_div_assoc]
    _ ≤ (2*r)^h * exp h :=
      mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp (h:ℝ) (by positivity) h) (by positivity)
    _ = _ := by
      rw [show exp (h:ℝ) = exp 1 ^ h by simpa using exp_nat_mul 1 h, ← mul_pow]
      congr 1
      ring

/-- Direct sum on a finite product grid. The successful rows are indexed
by α, the complete product grid by β and an orthonormal basis of a space
containing the restricted rows by κ. There is no assumption that a row's
factors depend only on their own input coordinates. -/
theorem direct_sum_fraction {α β κ : Type}
    [Fintype α] [fb : Fintype β] [Fintype κ] [DecidableEq κ]
    (e : α ↪ β) (W : α → β → ℝ)
    (B : κ → α → ℝ) (c : α → κ → ℝ)
    {h s : ℕ} {r A : ℝ} (hr : 0 < r)
    (htens : ∀ i, TensorRow β fb h (W i))
    (hdiag : ∀ i, W i (e i) = 1)
    (ho : OrthoRows B)
    (hspan : ∀ i j, W i (e j) = ∑ k, c i k * B k j)
    (hdim : (Fintype.card κ : ℝ) ≤ A^s * (2 * exp 1 * r)^h) :
    (Fintype.card α : ℝ) / (r^2)^h ≤ A^s * (4 * exp 1 / r)^h := by
  have hcount := orthogonal_rank_bound (fun i j => W i (e j)) B c ho hspan hdiag
    (show 0 < (2:ℝ)^h by positivity) (fun i => restricted_energy e (htens i))
  rw [div_le_iff₀ (by positivity : 0 < (r^2)^h)]
  apply le_trans (hcount.trans (mul_le_mul_of_nonneg_left hdim (by positivity)))
  rw [mul_assoc (A^s), ← mul_pow]
  have heq : 4 * exp 1 / r * r^2 = 2 * (2 * exp 1 * r) := by
    field_simp
    ring
  rw [heq, mul_pow (2:ℝ) (2 * exp 1 * r) h]
  exact le_of_eq (by ring)

/-- Full finite-grid conclusion from the circuit's combinatorial
dimension budget. Here D is the degree bound plus h. -/
theorem direct_sum_from_dimension {α β κ : Type}
    [Fintype α] [fb : Fintype β] [Fintype κ] [DecidableEq κ]
    (e : α ↪ β) (W : α → β → ℝ)
    (B : κ → α → ℝ) (c : α → κ → ℝ)
    {h s D A : ℕ} {r : ℝ} (hr : 0 < r)
    (htens : ∀ i, TensorRow β fb h (W i))
    (hdiag : ∀ i, W i (e i) = 1)
    (ho : OrthoRows B)
    (hspan : ∀ i j, W i (e j) = ∑ k, c i k * B k j)
    (hdegree : (D:ℝ) ≤ 2 * r * h)
    (hdim : Fintype.card κ ≤ A^s * D.choose h) :
    (Fintype.card α : ℝ) / (r^2)^h ≤ (A:ℝ)^s * (4 * exp 1 / r)^h := by
  apply direct_sum_fraction e W B c hr htens hdiag ho hspan
  have hcast : (Fintype.card κ : ℝ) ≤ (A:ℝ)^s * (D.choose h : ℝ) := by
    exact_mod_cast hdim
  exact hcast.trans (mul_le_mul_of_nonneg_left (monomial_count hr hdegree) (by positivity))

/-- Quantitative lower bound on paid work for an everywhere successful
grid at fixed h, with constants independent of h. -/
theorem work_lower {h s : ℕ} {A r : ℝ} (hA : 1 < A) (hr : 0 < r)
    (hall : 1 ≤ A^s * (4 * exp 1 / r)^h) :
    (h:ℝ) * log (r / (4 * exp 1)) / log A ≤ (s:ℝ) := by
  have hpos : 0 < A := by linarith
  have hl := log_le_log (by norm_num : (0:ℝ) < 1) hall
  rw [log_one, log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_div (by positivity) hr.ne'] at hl
  rw [div_le_iff₀ (log_pos hA), log_div hr.ne' (by positivity)]
  linarith


/-- With r near sqrt(b/32), the lower bound is linear in h log b
up to an explicit correction linear in h. -/
theorem work_lower_at_scale {h s : ℕ} {A r b : ℝ} (hA : 1 < A)
    (hr : 0 < r) (hb : 0 < b) (hbscale : b ≤ 128 * r^2)
    (hall : 1 ≤ A^s * (4 * exp 1 / r)^h) :
    (h:ℝ) * ((log b - log 128)/2 - log (4 * exp 1)) ≤ (s:ℝ) * log A := by
  have hs := (div_le_iff₀ (log_pos hA)).mp (work_lower hA hr hall)
  have hlog := log_le_log hb hbscale
  rw [log_mul (by norm_num) (by positivity), log_pow] at hlog
  rw [log_div hr.ne' (by positivity)] at hs
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  push_cast at hlog
  linarith

/-- Combined lower bound for an everywhere successful grid. This uses
the actual orthonormal spanning coefficients, a combinatorial dimension
bound and normalized tensor features, without an assumed pass bound. -/
theorem uniform_direct_sum {α β κ : Type}
    [Fintype α] [fb : Fintype β] [Fintype κ] [DecidableEq κ]
    (e : α ↪ β) (W : α → β → ℝ)
    (B : κ → α → ℝ) (c : α → κ → ℝ)
    {h s D A : ℕ} {r b : ℝ} (hr : 0 < r) (hA : 1 < A)
    (hb : 0 < b) (hscale : b ≤ 128*r^2)
    (htens : ∀ i, TensorRow β fb h (W i))
    (hdiag : ∀ i, W i (e i) = 1)
    (ho : OrthoRows B)
    (hspan : ∀ i j, W i (e j) = ∑ k, c i k * B k j)
    (hdegree : (D:ℝ) ≤ 2 * r * h)
    (hdim : Fintype.card κ ≤ A^s * D.choose h)
    (hfull : (Fintype.card α : ℝ) = (r^2)^h) :
    (h:ℝ) * ((log b - log 128)/2 - log (4 * exp 1)) ≤ (s:ℝ) * log A := by
  have hpass := direct_sum_from_dimension e W B c hr htens hdiag ho hspan hdegree hdim
  rw [hfull, div_self (by positivity : (r^2)^h ≠ 0)] at hpass
  exact work_lower_at_scale (by exact_mod_cast hA) hr hb hscale hpass

/-- Convert the dyadic radius in the application to an integral power
inequality. The bound applies to any fraction of successful grid rows. -/
theorem dyadic_pass {h s d : ℕ} {x : ℝ}
    (hpass : x ≤ (3:ℝ)^s * (4 * exp 1 / 2^(d+4))^h) :
    x * 2^(d*h) ≤ (3:ℝ)^s := by
  have hratio : 4 * exp 1 / (2:ℝ)^(d+4) ≤ 1 / 2^d := by
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have he : 4 * exp 1 ≤ (2:ℝ)^4 := by linarith [exp_one_lt_d9]
    rw [one_mul, mul_comm ((2:ℝ)^d)]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  rw [← le_div_iff₀ (by positivity : (0:ℝ) < 2^(d*h))]
  refine hpass.trans ?_
  have hp := pow_le_pow_left₀ (by positivity) hratio h
  rw [div_pow (1:ℝ) ((2:ℝ)^d) h, one_pow, ← pow_mul] at hp
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (3:ℝ)^s)

/-- Exact arithmetic behind the depth-14 bound, without rounding logs. -/
theorem depth14_constants :
    (3:ℕ)^18028 < 2^(2041*14) ∧ 2^(2041*14) ≤ (3:ℕ)^18029 ∧
    3^16058 * 2^3122 < (2:ℕ)^(2041*14) := by
  decide +kernel

private theorem cast_le_dyadic {d h s : ℕ}
    (hpass : (2:ℝ)^(d*h) ≤ 3^s) : (2:ℕ)^(d*h) ≤ 3^s := by
  exact_mod_cast hpass

private theorem cast_lt_dyadic {d h s k : ℕ}
    (hpass : (3:ℕ)^s * 2^k < 2^(d*h)) : (3:ℝ)^s * 2^k < 2^(d*h) := by
  exact_mod_cast hpass

private theorem work_floor {m d h s : ℕ}
    (harm : (3:ℕ)^m < 2^(d*h))
    (hall : 1 ≤ (3:ℝ)^s * (4 * exp 1 / 2^(d+4))^h) :
    m+1 ≤ s := by
  have hp := dyadic_pass (d := d) (h := h) hall
  rw [one_mul] at hp
  have hpn : (2:ℕ)^(d*h) ≤ 3^s := cast_le_dyadic hp
  by_contra! hs
  have hbad := Nat.pow_le_pow_right (show 0 < 3 by decide) (show s ≤ m by omega)
  exact (not_lt_of_ge (hpn.trans hbad)) harm

private theorem pass_floor {m d h s k : ℕ} {x : ℝ} (hs : s ≤ m)
    (harm : (3:ℕ)^m * 2^k < 2^(d*h))
    (hpass : x ≤ (3:ℝ)^s * (4 * exp 1 / 2^(d+4))^h) :
    x < 1 / 2^k := by
  have hp := dyadic_pass (d := d) (h := h) hpass
  have hsmall : (3:ℝ)^s * 2^k < 2^(d*h) := by
    have hi : (3:ℕ)^s * 2^k < 2^(d*h) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)) harm
    exact cast_lt_dyadic hi
  have hden : 0 < (2:ℝ)^(d*h) := by positivity
  apply lt_of_le_of_lt ((le_div_iff₀ hden).mpr hp)
  rw [div_lt_div_iff₀ hden (by positivity), one_mul]
  exact hsmall

/-- The depth-14 pass-fraction estimate forces at least 18029 paid
gates for a uniform pass, strictly exceeding the forward budget 16058. -/
theorem depth14_work {s : ℕ}
    (hall : 1 ≤ (3:ℝ)^s * (4 * exp 1 / 2^(2041+4))^14) :
    18029 ≤ s :=
  work_floor (m := 18028) (d := 2041) (h := 14) depth14_constants.1 hall

/-- At the forward budget at depth 14 the passing fraction is less
than one in 2^3122. -/
theorem depth14_pass {s : ℕ} {x : ℝ} (hs : s ≤ 16058)
    (hpass : x ≤ (3:ℝ)^s * (4 * exp 1 / 2^(2041+4))^14) :
    x < 1 / 2^3122 :=
  pass_floor (d := 2041) (h := 14) (k := 3122) hs depth14_constants.2.2 hpass

/-- Subset expansion for a row's set of successful coordinates. -/
theorem pass_expansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (t : ℝ) :
    (1 + t)^S.card =
      ∑ T ∈ (univ : Finset ι).powerset, if T ⊆ S then t^T.card else 0 := by
  have hfilter : (univ : Finset ι).powerset.filter (fun T => T ⊆ S) = S.powerset := by
    ext T
    simp
  rw [← sum_filter, hfilter]
  simpa using (prod_one_add (f := fun _ : ι => t) S)

/-- Average over finitely many rows.  No independence assumptions.
The weight of the event that every coordinate in T passes is the inner
sum in hjoint. The empty subset is also included. -/
theorem success_moment {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    (S : α → Finset ι) (μ : α → ℝ) {C p t : ℝ} (ht : 0 ≤ t)
    (hjoint : ∀ T : Finset ι,
       (∑ a, if T ⊆ S a then μ a else 0) ≤ C * p^T.card) :
    ∑ a, μ a * (1+t)^(S a).card ≤ C * (1+t*p)^(Fintype.card ι) := by
  have hp : (1+t*p)^(Fintype.card ι) = ∑ T ∈ (univ : Finset ι).powerset, (t*p)^T.card := by
    simpa using (prod_one_add (f := fun _ : ι => t*p) univ)
  simp_rw [pass_expansion (S _) t]
  simp only [mul_sum]
  rw [sum_comm, hp, mul_sum]
  apply sum_le_sum
  intro T _
  calc
    _ = (∑ a, if T ⊆ S a then μ a else 0) * t^T.card := by
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      by_cases h : T ⊆ S a <;> simp [h]
    _ ≤ C * p^T.card * t^T.card := mul_le_mul_of_nonneg_right (hjoint T) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Finite Jensen inequality for a positive exponential moment, proved
from the supporting line to the exponential at the weighted mean. -/
theorem finite_exp_mean {α : Type} [Fintype α] (z μ : α → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hunit : ∑ a, μ a = 1) :
    exp (∑ a, μ a * z a) ≤ ∑ a, μ a * exp (z a) := by
  let m := ∑ a, μ a * z a
  have hmean : (∑ a, μ a * (z a - m + 1)) = 1 := by
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
    rw [← sum_mul, hunit, one_mul]
    change m - m + 1 = 1
    ring
  calc
    _ = ∑ a, μ a * (z a - m + 1) * exp m := by rw [← sum_mul, hmean, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hμ a)
      rw [← le_div_iff₀ (exp_pos m), ← exp_sub]
      exact add_one_le_exp _

/-- Convert joint finite-grid estimates into a lower bound proportional
to the mean number of successful coordinates. Here (sum μ(a) |S(a)|)
is h times the mean fraction, and p is the per-coordinate cost factor. -/
theorem finite_mean_work {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    (S : α → Finset ι) (μ : α → ℝ)
    {A p : ℝ} {s : ℕ} (hA : 0 < A) (hp : 0 < p)
    (hμ : ∀ a, 0 ≤ μ a) (hunit : ∑ a, μ a = 1)
    (hjoint : ∀ T : Finset ι,
       (∑ a, if T ⊆ S a then μ a else 0) ≤ A^s * p^T.card) :
    (∑ a, μ a * ((S a).card : ℝ)) * log (1 + 1/p) -
      (Fintype.card ι : ℝ) * log 2 ≤ (s:ℝ) * log A := by
  have hmoment := success_moment S μ (show 0 ≤ 1/p by positivity) hjoint
  rw [one_div, inv_mul_cancel₀ hp.ne', one_add_one_eq_two] at hmoment
  have hlog : 0 < 1 + p⁻¹ := by positivity
  have hj := finite_exp_mean (fun i => ((S i).card : ℝ) * log (1 + p⁻¹)) μ hμ hunit
  simp only [exp_nat_mul, exp_log hlog] at hj
  have h := log_le_log (exp_pos _) (hj.trans hmoment)
  rw [log_exp, log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  rw [one_div, sum_mul]
  simp only [mul_assoc] at *
  linarith

end Separation.DirectSum

