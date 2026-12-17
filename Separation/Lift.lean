import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The width-twelve pre-normalized Gaussian mean shift block.
The algebraic lift is accounted for separately. Matrix rows are indexed
from zero. The unused feedforward branch is identically zero. -/

namespace Separation.Lift

open Finset Real

noncomputable section

variable {n d : ℕ}

def radicand (x y : ℝ) := 4 - (x^2 + y^2 + (y^2)^2)

def token (x y : ℝ) : Fin 12 → ℝ :=
  ![x, y, y^2, 1, -x, -y, -(y^2), -1, √(radicand x y), -√(radicand x y), 0, 0]

theorem radicand_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    1 ≤ radicand x y := by
  have h₁ := (sq_le_one_iff_abs_le_one x).mpr hx
  have h₂ := (sq_le_one_iff_abs_le_one y).mpr hy
  have h₃ := (sq_le_one_iff_abs_le_one (y^2)).mpr (by rwa [abs_of_nonneg (sq_nonneg _)])
  unfold radicand
  linarith

theorem token_moments {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (∑ i, token x y i) = 0 ∧ (∑ i, (token x y i)^2) = 10 := by
  have h := Real.sq_sqrt (show 0 ≤ radicand x y by linarith [radicand_bound hx hy])
  constructor
  · simp [Fin.sum_univ_succ, token]
    ring
  · simp [Fin.sum_univ_succ, token, h]
    unfold radicand
    ring

def center (u : Fin 12 → ℝ) (i : Fin 12) := u i - (∑ j, u j) / 12

def normalize (η : ℝ) (u : Fin 12 → ℝ) (i : Fin 12) :=
  center u i / Real.sqrt (η + (∑ j, (center u j)^2) / 12)

def scale (η : ℝ) := Real.sqrt (η + 5/6)

theorem normalize_token (η : ℝ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i : Fin 12) :
    normalize η (token x y) i = token x y i / scale η := by
  have hc : center (token x y) = token x y := by
    ext j
    simp [center, (token_moments hx hy).1]
  rw [normalize, hc, (token_moments hx hy).2, scale, show (10:ℝ)/12 = 5/6 by norm_num]

def singleRow (j : Fin d) (a : ℝ) (k : Fin d) := if k = j then a else 0

def dot (w z : Fin d → ℝ) := ∑ j, w j * z j

theorem single_dot (j : Fin d) (a : ℝ) (z : Fin d → ℝ) :
    dot (singleRow j a) z = a * z j := by
  simp [dot, singleRow, ite_mul]

def query (η : ℝ) : Fin 2 → Fin 12 → ℝ :=
  ![singleRow 0 (√2 * scale η), singleRow 3 (√2 * scale η)]

def key (η : ℝ) : Fin 2 → Fin 12 → ℝ :=
  ![singleRow 1 (scale η), singleRow 2 (-scale η/2)]

def value (η : ℝ) : Fin 2 → Fin 12 → ℝ :=
  ![singleRow 1 (scale η), 0]

def writeMap (i : Fin 12) : Fin 2 → ℝ :=
  if i = 10 then singleRow 0 1 else 0

def readMap : Fin 12 → ℝ := singleRow 10 1

def count (w : Fin d → ℝ) := #{i | w i ≠ 0}

theorem count_one {a : ℝ} (ha : a ≠ 0) (j : Fin d) :
    count (singleRow j a) = 1 := by
  have ht : ∀ k, singleRow j a k ≠ 0 ↔ k = j := by
    intro k
    by_cases h : k = j <;> simp [singleRow, h, ha]
  unfold count
  rw [filter_congr (fun k _ => ht k)]
  simp [filter_eq']

theorem count_zero : count (0 : Fin d → ℝ) = 0 := by simp [count]

theorem seven_coefficients {η : ℝ} (hη : 0 < η) :
    (∑ i, count (query η i)) + (∑ i, count (key η i)) +
    (∑ i, count (value η i)) + (∑ i, count (writeMap i)) + count readMap = 7 := by
  have hs : 0 < scale η := by unfold scale; positivity
  have hq : √2 * scale η ≠ 0 := by positivity
  have hk : -scale η/2 ≠ 0 := by have := hs.ne'; exact div_ne_zero (neg_ne_zero.mpr this) (by norm_num)
  have hw : (∑ i, count (writeMap i)) = 1 := by
    have h (i) : count (writeMap i) = if i = 10 then 1 else 0 := by
      by_cases hi : i = 10 <;> simp [writeMap, hi, count_one one_ne_zero, count_zero]
    simp [h]
  rw [hw]
  simp [query, key, value, readMap, Fin.sum_univ_succ, count_one hq,
    count_one hk, count_one hs.ne', count_one one_ne_zero, count_zero]

def project (η : ℝ) (W : Fin 2 → Fin 12 → ℝ) (x y : ℝ) (i : Fin 2) :=
  dot (W i) (normalize η (token x y))

theorem projections {η x y : ℝ} (hη : 0 < η) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    project η (query η) x y = ![√2*x, √2] ∧
    project η (key η) x y = ![y, -(y^2)/2] ∧
    project η (value η) x y = ![y, 0] := by
  have hs : scale η ≠ 0 := by unfold scale; positivity
  have hz : dot (0 : Fin 12 → ℝ) (normalize η (token x y)) = 0 := by simp [dot]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext j
    fin_cases j <;>
      simp [project, query, key, value, single_dot, normalize_token η hx hy, hz] <;> simp [token] <;>
      field_simp


def score (η : ℝ) (x y : Fin n → ℝ) (i j : Fin n) :=
  dot (project η (query η) (x i) (y i)) (project η (key η) (x j) (y j)) / √2

def head (η : ℝ) (x y : Fin n → ℝ) (i : Fin n) (k : Fin 2) :=
  (∑ j, exp (score η x y i j) * project η (value η) (x j) (y j) k) /
    ∑ j, exp (score η x y i j)

def block (η : ℝ) (x y : Fin n → ℝ) (i : Fin n) :=
  dot readMap (fun r => token (x i) (y i) r + dot (writeMap r) (head η x y i))

def meanShift (x : ℝ) (y : Fin n → ℝ) :=
  (∑ j, exp (-((x-y j)^2)/2) * y j) / ∑ j, exp (-((x-y j)^2)/2)

theorem score_exact {η : ℝ} {x y : Fin n → ℝ}
    (hη : 0 < η) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (i j : Fin n) :
    score η x y i j = (x i)^2 / 2 + -((x i-y j)^2)/2 := by
  rw [score, (projections hη (hx i) (hy i)).1, (projections hη (hx j) (hy j)).2.1]
  simp [dot, Fin.sum_univ_succ]
  have hs : √2 ≠ 0 := by positivity
  field_simp
  ring

theorem head_exact {η : ℝ} {x y : Fin n → ℝ}
    (hη : 0 < η) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (i : Fin n) :
    head η x y i 0 = meanShift (x i) y := by
  have hv (j : Fin n) : project η (value η) (x j) (y j) 0 = y j := by
    rw [(projections hη (hx j) (hy j)).2.2]
    rfl
  unfold head meanShift
  simp_rw [hv, score_exact hη hx hy, exp_add, mul_assoc]
  rw [← mul_sum, ← mul_sum, mul_div_mul_left _ _ (exp_pos _).ne']

theorem block_exact {η : ℝ} {x y : Fin n → ℝ}
    (hη : 0 < η) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (i : Fin n) :
    block η x y i = meanShift (x i) y := by
  rw [block, readMap, single_dot, writeMap, if_pos rfl, single_dot, head_exact hη hx hy]
  simp [token]

theorem tied_exact {η : ℝ} {y : Fin n → ℝ}
    (hη : 0 < η) (hy : ∀ i, |y i| ≤ 1) (i : Fin n) :
    block η y y i = meanShift (y i) y := block_exact hη hy hy i


/- A tree realization of the preprocessing map. Multiplication by -1 is
   charged. An order-two radical takes the square root of the absolute value.
   This count uses no sharing even within one token. -/

inductive Expr
  | x
  | y
  | constant (c : ℝ)
  | add (a b : Expr)
  | mul (a b : Expr)
  | radical (a : Expr)

def Expr.eval (x y : ℝ) : Expr → ℝ
  | .x => x
  | .y => y
  | .constant c => c
  | .add a b => a.eval x y + b.eval x y
  | .mul a b => a.eval x y * b.eval x y
  | .radical a => Real.sqrt |a.eval x y|

def Expr.gates : Expr → ℕ
  | .x | .y | .constant _ => 0
  | .add a b | .mul a b => a.gates + b.gates + 1
  | .radical a => a.gates + 1

def Expr.negated (a : Expr) := Expr.mul (.constant (-1)) a
def Expr.squared (a : Expr) := Expr.mul a a

def padding : Expr :=
  .radical (.add (.constant 4) (Expr.negated
    (.add (.add (Expr.squared .x) (Expr.squared .y)) (Expr.squared (Expr.squared .y)))))

def liftExpr : Fin 12 → Expr :=
  ![.x, .y, Expr.squared .y, .constant 1, Expr.negated .x, Expr.negated .y,
    Expr.negated (Expr.squared .y), .constant (-1), padding, padding.negated,
    .constant 0, .constant 0]

theorem padding_eval {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    padding.eval x y = Real.sqrt (radicand x y) := by
  have h : 0 ≤ radicand x y := by linarith [radicand_bound hx hy]
  have e : 4 + -1 * (x*x + y*y + y*y*(y*y)) = radicand x y := by unfold radicand; ring
  simp only [padding, Expr.eval, Expr.negated, Expr.squared, e, abs_of_nonneg h]

theorem lift_eval {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (fun i => (liftExpr i).eval x y) = token x y := by
  ext i
  fin_cases i <;>
    simp [liftExpr, token, Expr.negated, Expr.squared, Expr.eval, padding_eval hx hy, pow_two]

theorem lift_cost (n : ℕ) :
    ∑ _i : Fin n, ∑ j, (liftExpr j).gates = 26 * n := by
  have ht : ∑ j, (liftExpr j).gates = 26 := by
    norm_num [Fin.sum_univ_succ, liftExpr, padding, Expr.gates, Expr.negated, Expr.squared]
  rw [ht, sum_const, card_fin, smul_eq_mul, mul_comm]

end
end Separation.Lift
