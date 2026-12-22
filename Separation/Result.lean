import Separation.Construct
import Separation.Diagonal
import Separation.Work
import Separation.Growth

/-!
The minimum below is over the explicit relaxed DAG language. The upper
witness uses only unary constants, unary projections, sums and products.
The numerical denominator uses the sparse evaluation schedule in Work.
-/
noncomputable section
namespace Separation.Overview
open Real Filter Topology
variable {L H n B κ : ℕ} {η : ℝ}

def approximation (n : ℕ) (i : Fin H) (x : Inputs H) :=
  (399/400) * (1 - coordinates x i)^n

private theorem partial_upper (hB : 2 ≤ B) (hk : 2 ≤ κ) (hn : 2 ≤ n)
    (U : Finset (Fin H)) :
    ∃ s W, Dag.Run coordinates (id : Channel.Lift H H) B κ s W ∧
      s ≤ U.card * (6 + 4 * Nat.log 2 n) ∧
      (∀ i : Fin H, (fun x => coordinates x i) ∈ W) ∧
      (∀ i ∈ U, approximation n i ∈ W) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨0,_,.input,Nat.zero_le _,?_,by simp⟩
    exact fun i => List.mem_ofFn.mpr ⟨i,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨s,W,h,hs,hw,hu⟩ := ih
    obtain ⟨r,T,hT,hr,hsub,hf⟩ := h.scaled_power hB hk (hw i) n (by omega)
    refine ⟨r,T,hT,?_,fun j => hsub (hw j),?_⟩
    · rw [Finset.card_insert_of_notMem hi,add_mul,one_mul]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hf
      · exact hsub (hu j hj)

/-- Attainable total costs. Each of the H outputs is a wire of the same run. -/
def costs (B κ H : ℕ) (η : ℝ) (n : ℕ) : Set ℕ :=
  {m | ∃ l : ℕ, 0 < l ∧ ∃ (ρ : Channel.Lift H l) (s : ℕ)
    (W : Dag.Values (Inputs H)) (g : Fin H → Inputs H → ℝ),
    Dag.Run coordinates ρ B κ s W ∧ Channel.cost ρ s = m ∧ (∀ i, g i ∈ W) ∧
    ∀ x i, |g i x / S η n (x i) - 1| ≤ 1/20}

theorem parallel_upper (hB : 2 ≤ B) (hk : 2 ≤ κ) (hH : 0 < H)
    (hη : 0 < η) (hn : 2 ≤ n) :
    ∃ m ∈ costs B κ H η n, m ≤ H * (7 + 4 * Nat.log 2 n) := by
  obtain ⟨s,W,h,hs,_,hout⟩ := partial_upper hB hk hn (Finset.univ : Finset (Fin H))
  rw [Finset.card_univ,Fintype.card_fin] at hs
  refine ⟨Channel.cost (id : Channel.Lift H H) s,⟨H,hH,id,s,W,approximation n,h,rfl,
    fun i => hout i (Finset.mem_univ i),?_⟩,?_⟩
  · exact fun x i => Mixed.scaled_power ((realization hη hn).2.1 (x i))
  · rw [Channel.cost_eq]
    calc
      _ ≤ H + H * (6 + 4 * Nat.log 2 n) := Nat.add_le_add_left hs _
      _ = _ := by ring

/-- A nonempty cost set makes the natural infimum an attained minimum. -/
theorem min_bounds (hB : 2 ≤ B) (hk : 2 ≤ κ) (hH : 0 < H)
    (hη : 0 < η) (hn : 2 ≤ n) :
    let M := sInf (costs B κ H η n)
    log n ≤ log 122880 + 4 * M * log ((2:ℝ)^κ * (B:ℝ)^2) ∧
      M ≤ H * (7 + 4 * Nat.log 2 n) := by
  obtain ⟨m,hm,hup⟩ := parallel_upper hB hk hH hη hn
  refine ⟨?_,(Nat.sInf_le hm).trans hup⟩
  obtain ⟨l,hl,ρ,s,W,g,h,he,hout,hr⟩ :=
    Nat.sInf_mem (show (costs B κ H η n).Nonempty from ⟨m,hm⟩)
  let i : Fin H := ⟨0,hH⟩
  have hlo := lower hB hη hn (restrict_output hl h (hout i)) (fun p => hr (diagonal H p) i)
  have hpos : 0 < 32 * log ((2:ℝ)^κ * (B:ℝ)^2) := by
    by_contra! hh
    exact (coefficient_pos hB κ).not_ge
      (div_nonpos_of_nonneg_of_nonpos (log_pos (by norm_num : (1:ℝ)<2)).le hh)
  have hlog : 0 ≤ log ((2:ℝ)^κ * (B:ℝ)^2) := by linarith
  have hs : s ≤ sInf (costs B κ H η n) := by rw [← he,Channel.cost_eq]; omega
  exact hlo.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num : (0:ℝ) ≤ 4)) hlog) _)

/-- The L-token specialization. -/
def classicalCost (B κ : ℕ) (η : ℝ) (L : ℕ) : ℝ :=
  (sInf (costs B κ L η (index L)) : ℕ)
def denominator (η : ℝ) (L : ℕ) : ℝ :=
  max (Stack.parameters η (index L)).length (Stack.work η (index L) L)

theorem cost_bounds (hB : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) (hL : 9 ≤ L) :
    coefficient B κ * 2^L ≤ classicalCost B κ η L ∧
      classicalCost B κ η L ≤ 2 * (L:ℝ) * 2^L := by
  have hp : 0 < L := by omega
  obtain ⟨m,hm,hup⟩ := parallel_upper hB hk hp hη (index_ge_two L)
  obtain ⟨l,hl,ρ,s,W,g,h,he,hout,hr⟩ :=
    Nat.sInf_mem (show (costs B κ L η (index L)).Nonempty from ⟨m,hm⟩)
  constructor
  · have hs : s ≤ sInf (costs B κ L η (index L)) := by rw [← he,Channel.cost_eq]; omega
    exact (parallel_lower hB hη hL hp hl h hout hr).trans (Nat.cast_le.mpr hs)
  · have hu : 7 + 4 * Nat.log 2 (index L) ≤ 2 * 2^L := by
      unfold index
      rw [Nat.log_pow (by decide : 1 < 2)]
      have heq : (2:ℕ)^L = 2^(L-2)*4 := by
        conv => lhs; rw [show L = (L-2)+2 by omega, pow_add]
        rfl
      have hq := Nat.pow_le_pow_right (n:=2) (by decide) (show 7 ≤ L-2 by omega)
      omega
    have hupper : sInf (costs B κ L η (index L)) ≤ 2 * L * 2^L := by
      apply (Nat.sInf_le hm).trans
      exact hup.trans ((Nat.mul_le_mul_left L hu).trans (by ring_nf; exact le_rfl))
    unfold classicalCost
    exact_mod_cast hupper

theorem denominator_bounds (hη : 0 < η) (hL : 9 ≤ L) :
    1 * (L:ℝ)^2 ≤ denominator η L ∧ denominator η L ≤ 84 * (L:ℝ)^2 := by
  have hw : L * L ≤ Stack.work η (index L) L ∧
      Stack.work η (index L) L ≤ 84 * L * L := by
    rw [Stack.work_exact hη (index_ge_two L) L, depth_exact hL,
      Nat.mul_comm 84 L, Nat.mul_assoc L 84]
    exact ⟨Nat.mul_le_mul_left L (by omega),Nat.mul_le_mul_left L (by omega)⟩
  have hs : (Stack.parameters η (index L)).length ≤ 84 * L ^ 2 := by
    rw [size_exact hη hL]
    have hll : L ≤ L^2 := by nlinarith
    omega
  have h₁ : 1 * L^2 ≤ max (Stack.parameters η (index L)).length (Stack.work η (index L) L) :=
    le_trans (by simpa [sq] using hw.1) (le_max_right _ _)
  have h₂ : max (Stack.parameters η (index L)).length (Stack.work η (index L) L) ≤ 84 * L^2 :=
    max_le hs (by simpa [sq,mul_assoc] using hw.2)
  unfold denominator
  exact_mod_cast And.intro h₁ h₂

theorem exponential_separation (hB : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, 2^(L/2) ≤ classicalCost B κ η L / denominator η L ∧
      classicalCost B κ η L / denominator η L ≤ 2^(2*L) :=
  Growth.exponential_bounds (coefficient_pos hB κ) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<84)
    ((eventually_ge_atTop 9).mono fun _ hL => cost_bounds hB hk hη hL)
    ((eventually_ge_atTop 9).mono fun _ hL => denominator_bounds hη hL)

theorem exponential_rate (hB : 2 ≤ B) (hk : 2 ≤ κ) (hη : 0 < η) :
    Tendsto (fun L => log (classicalCost B κ η L / denominator η L) / log 2 / L)
      atTop (𝓝 1) :=
  Growth.log_ratio_tendsto (coefficient_pos hB κ) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<84)
    ((eventually_ge_atTop 9).mono fun _ hL => cost_bounds hB hk hη hL)
    ((eventually_ge_atTop 9).mono fun _ hL => denominator_bounds hη hL)

end Separation.Overview
