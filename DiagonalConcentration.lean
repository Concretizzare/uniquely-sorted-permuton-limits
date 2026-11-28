module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counts use zero-based positions and values throughout. -/
@[expose] public section

namespace Unique231.Concentration

open Finset
variable {n : ℕ}

def pair (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  if i < j ∧ p j < p i then 1 else 0

def inversionCount (p : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j, pair p i j

def increasingCount (p : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ p i < p j then 1 else 0

def gap (i j : Fin n) : ℕ := (i.val - j.val) + (j.val - i.val)

private theorem rank_eq (i : Fin n) :
    (∑ j : Fin n, if j < i then 1 else 0 : ℕ) = i.val := by
  rw [← Finset.card_filter]
  rw [show (univ.filter (· < i)) = Iio i by ext; simp]
  exact Fin.card_Iio i

private theorem value_rank_eq (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ j : Fin n, if p j < p i then 1 else 0 : ℕ) = (p i).val :=
  (Equiv.sum_comp p (fun j => if j < p i then (1 : ℕ) else 0)).trans (rank_eq (p i))

private theorem rank_bounds (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (p i).val ≤ i.val + ∑ j, pair p i j ∧
    i.val ≤ (p i).val + ∑ j, pair p j i := by
  rw [← rank_eq i, ← value_rank_eq p i, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    by_cases h : p j < p i
    · by_cases k : j < i
      · simp [h, k]
      · have ne : i ≠ j := fun e => (ne_of_lt h) (congrArg p e.symm)
        have lt : i < j := lt_of_le_of_ne (le_of_not_gt k) ne
        simp [pair, h, k, lt]
    · simp [h]
  · apply Finset.sum_le_sum
    intro j _
    by_cases k : j < i
    · by_cases h : p j < p i
      · simp [h, k]
      · have ne : p i ≠ p j := fun e => k.ne (p.injective e).symm
        have lt : p i < p j := lt_of_le_of_ne (le_of_not_gt h) ne
        simp [pair, h, k, lt]
    · simp [k]

/-- The total footrule displacement is at most twice the number of inversions. -/
theorem total_gap_le (p : Equiv.Perm (Fin n)) :
    ∑ i, gap i (p i) ≤ 2 * inversionCount p := by
  calc
    _ ≤ ∑ i, ((∑ j, pair p i j) + ∑ j, pair p j i) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁,h₂⟩ := rank_bounds p i
      unfold gap
      omega
    _ = 2 * inversionCount p := by
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => pair p j i)]
      simp [inversionCount, Nat.two_mul]

/-- Number of points at displacement at least k, with their threshold weight. -/
theorem diagonal_tail (p : Equiv.Perm (Fin n)) (k : ℕ) :
    k * (univ.filter (fun i => k ≤ gap i (p i))).card ≤ 2 * inversionCount p := by
  calc
    _ = ∑ i, if k ≤ gap i (p i) then k else 0 := by
      simp [Finset.sum_ite, Nat.mul_comm]
    _ ≤ ∑ i, gap i (p i) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ ≤ _ := total_gap_le p

theorem reflected_inversions (p : Equiv.Perm (Fin n)) :
    inversionCount (p.trans Fin.revPerm) = increasingCount p := by
  simp [inversionCount, increasingCount, pair, Fin.revPerm]

theorem antidiagonal_tail (p : Equiv.Perm (Fin n)) (k : ℕ) :
    k * (univ.filter (fun i => k ≤ gap i (p i).rev)).card ≤ 2 * increasingCount p := by
  rw [← reflected_inversions p]
  exact diagonal_tail (p.trans Fin.revPerm) k

private theorem cell_gap (i j : Fin n) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |((i.val : ℝ) + x) - (j.val + y)| ≤ (gap i j : ℝ) + 1 := by
  rcases le_total i.val j.val with h | h
  · rw [gap, Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]
    rw [abs_le]
    have hv : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    constructor <;> linarith
  · rw [gap, Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]
    rw [abs_le]
    have hv : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
    constructor <;> linarith

/-- For any points chosen inside the occupied permutation squares, the
sum of vertical distances to the diagonal in grid units is at most 2K+n. -/
theorem diagonal_cell_cost (p : Equiv.Perm (Fin n)) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∑ i, |((i.val : ℝ) + x i) - ((p i).val + y i)| ≤
      ((2 * inversionCount p + n : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ i, ((gap i (p i) : ℝ) + 1) :=
      Finset.sum_le_sum (fun i _ => cell_gap i (p i) (hx i) (hy i))
    _ = ((∑ i, gap i (p i) + n : ℕ) : ℝ) := by
      simp [Finset.sum_add_distrib, Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast Nat.add_le_add_right (total_gap_le p) n

/-- Apply the same grid estimate to an arbitrary point in each reflected square. -/
theorem antidiagonal_cell_cost (p : Equiv.Perm (Fin n)) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∑ i, |((i.val : ℝ) + x i) - ((p i).rev.val + y i)| ≤
      ((2 * increasingCount p + n : ℕ) : ℝ) := by
  rw [← reflected_inversions p]
  exact diagonal_cell_cost (p.trans Fin.revPerm) x y hx hy

open MeasureTheory

/-- Unscaled sum of costs for a single point chosen in each occupied square. -/
noncomputable def cellCost (p : Equiv.Perm (Fin n))
    (x y : Fin n → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ i, |((i.val : ℝ) + x i) - ((p i).val + y i)|

/-- Randomize the within-cell offsets by any probability law. Division by
the grid size and by the number of points gives the normalized mean cost. -/
theorem expected_cell_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : Equiv.Perm (Fin n))
    (x y : Ω → Fin n → Set.Icc (0 : ℝ) 1)
    (hint : Integrable (fun ω => cellCost p (x ω) (y ω)) μ) :
    (∫ ω, cellCost p (x ω) (y ω) ∂μ) / (n : ℝ)^2 ≤
      ((2 * inversionCount p + n : ℕ) : ℝ) / (n : ℝ)^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∫ _ω, ((2 * inversionCount p + n : ℕ) : ℝ) ∂μ := by
      apply integral_mono hint (integrable_const _)
      intro ω
      exact diagonal_cell_cost p _ _ (fun i => (x ω i).property) (fun i => (y ω i).property)
    _ = _ := by simp

open Filter Topology

/-- A subquadratic count (or mean count) suffices for the normalized cost
in the preceding coupling bound to tend to zero. -/
theorem tendsto_from_subquadratic (b d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hbound : ∀ n, d n ≤ (2 * b n + n) / (n : ℝ)^2)
    (hb : Tendsto (fun n => b n / (n : ℝ)^2) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => 2 * (b n / (n : ℝ)^2) + (n : ℝ)⁻¹)
      atTop (𝓝 0) := by simpa using (hb.const_mul 2).add hi
  refine squeeze_zero hd (fun n => (hbound n).trans_eq ?_) hu
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

/-- For a sequence of arbitrary permutations, a vanishing normalized inversion
count forces the expected diagonal coupling cost to vanish. -/
theorem expected_cost_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : (n : ℕ) → Equiv.Perm (Fin n))
    (x y : (n : ℕ) → Ω → Fin n → Set.Icc (0 : ℝ) 1)
    (hint : ∀ n, Integrable (fun ω => cellCost (p n) (x n ω) (y n ω)) μ)
    (hinv : Tendsto (fun n => (inversionCount (p n) : ℝ) / (n : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ ω, cellCost (p n) (x n ω) (y n ω) ∂μ) / (n : ℝ)^2)
      atTop (𝓝 0) := by
  apply tendsto_from_subquadratic (fun n => (inversionCount (p n) : ℝ)) _ _ _ hinv
  · intro n
    apply div_nonneg _ (sq_nonneg _)
    apply integral_nonneg
    intro ω
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · intro n
    simpa using expected_cell_cost μ (p n) (x n) (y n) (hint n)

end Unique231.Concentration
