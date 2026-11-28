module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Sublists
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Portmanteau
import DefantLimit231

/-!
# Proof of the independent Challenge statement

The statement definitions are identical to Challenge. Proofs are supplied by
the source development in DefantLimit231.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal
noncomputable section

namespace DefantProblem8

/-- West's map reads the left and right parts recursively, then appends the maximum. -/
def west (w : List ℕ) : List ℕ :=
  if h : w = [] then [] else
    let M := w.max h
    let j := w.idxOf M
    west (w.take j) ++ west (w.drop (j + 1)) ++ [M]
termination_by w.length
decreasing_by
  all_goals have hj := List.idxOf_lt_length_of_mem (List.max_mem h)
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- List the zero-based values of a permutation in position order. -/
def word {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (p i).val

/-- A 231 occurrence is a subsequence with the last value smallest and the middle value largest. -/
def is231 : List ℕ → Bool
  | [a, b, c] => decide (c < a ∧ a < b)
  | _ => false

def avoids231 (w : List ℕ) : Bool := !(w.sublists.any is231)

/-- Count preimages among every permutation of the same size. -/
def fiber {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun q => west (word q) = word p

def family (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => avoids231 (word p) ∧ (fiber p).card = 1

scoped instance permutationMeasurableSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Uniform law on a nonempty finite set of permutations. -/
def uniformLaw {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) (hS : S.Nonempty) :
    ProbabilityMeasure (Equiv.Perm (Fin n)) :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ p ∈ S, Measure.dirac p, ⟨by
    have h : S.card ≠ 0 := hS.card_pos.ne'
    simp [ENNReal.inv_mul_cancel, h]⟩⟩

abbrev UnitSquare := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

/-- Scale and translate the unit square into the cell at (i, p(i)). -/
def inCell {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (u : UnitSquare) :
    ℝ × ℝ :=
  ((i.val + (u.1 : ℝ)) / (n + 1 : ℝ), ((p i).val + (u.2 : ℝ)) / (n + 1 : ℝ))

/-- Give the uniform area measure of every occupied cell equal mass. -/
def squarePermuton {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    ProbabilityMeasure (ℝ × ℝ) :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.map (inCell p i) (volume : Measure UnitSquare),
    ⟨by simp [ENNReal.inv_mul_cancel]⟩⟩

/-- Push forward the uniform distribution along the diagonal. -/
def diagonalLaw : ProbabilityMeasure (ℝ × ℝ) :=
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  μ.toProbabilityMeasure.map (fun t => (t, t))

private theorem west_agrees (w : List ℕ) : west w = Unique231.Defant.west w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    rw [west.eq_def w, Unique231.Defant.west.eq_def w]
    by_cases hw : w = []
    · rw [dite_eq_left hw, dite_eq_left hw]
    · simp only [dite_eq_right hw]
      let j := w.idxOf (w.max hw)
      have hj : j < w.length := List.idxOf_lt_length_of_mem (List.max_mem hw)
      have htake : (w.take j).length < w.length := by simp only [List.length_take]; omega
      have hdrop : (w.drop (j + 1)).length < w.length := by simp only [List.length_drop]; omega
      rw [ih (w.take j) htake, ih (w.drop (j + 1)) hdrop]

private theorem family_agrees (n : ℕ) : family n = Unique231.Defant.family n := by
  simp only [family, Unique231.Defant.family, fiber, Unique231.Defant.fiber, west_agrees]
  rfl

theorem family_nonempty (m : ℕ) : (family (2 * m + 1)).Nonempty := by
  rw [family_agrees]
  exact Unique231.Defant.family_nonempty m

/-- The probability of missing any weak neighborhood of the diagonal tends to zero. -/
theorem uniform_231_diagonal :
    ∀ V ∈ 𝓝 diagonalLaw, Tendsto
      (fun m : ℕ => (uniformLaw (family (2 * m + 1)) (family_nonempty m)).toMeasure.real
        {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  intro V hV
  convert Unique231.Defant.uniform_231_diagonal V hV using 1
  funext m
  generalize_proofs hS hT
  have h := family_agrees (2 * m + 1)
  revert hS hT
  rw [h]
  intros
  rfl

end DefantProblem8
