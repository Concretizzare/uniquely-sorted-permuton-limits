module

public import Lagrange231
public import MomentInput231
import Mathlib.Tactic

/-! The diagonal permuton limit for uniform uniquely sorted 231-avoiders.
All counts and moments in the proof come from the finite West-map family. -/

@[expose] public section

namespace Unique231.Defant

open Filter PowerSeries CoefficientBound
open scoped Topology

local instance (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

/-- The physical counting coefficient at odd size, including the singleton. -/
theorem family_card_closed (m : ℕ) :
    ((family (2 * m + 1)).card : ℝ) = countCoefficient m := by
  have h := Lagrange.coeff_quartic_count OddSeries.quartic m
  rw [← OddSeries.count_eq, OddSeries.coeff_count] at h
  unfold countCoefficient
  simpa using congrArg (algebraMap ℚ ℝ) h

/-- Subquadratic mean inversion count with the semilength as size parameter. -/
theorem mean_inversions_subquadratic :
    Tendsto (fun m : ℕ => ((inversionTotal (2 * m + 1) : ℝ) /
      (family (2 * m + 1)).card) / (m : ℝ)^2) atTop (𝓝 0) := by
  simp only [div_div, family_card_closed]
  apply mean_subquadratic
  intro m hm
  rw [← MomentInput.coeff_physical, MomentInput.physical_composition,
    Lagrange.coeff_subst_quartic MomentInput.quartic _ hm]
  simp only [coeff_momentInput]

/-- Subquadratic mean inversion count in the actual permutation length. -/
theorem mean_inversions_over_length_sq :
    Tendsto (fun m : ℕ => ((inversionTotal (2 * m + 1) : ℝ) /
      (family (2 * m + 1)).card) / ((2 * m + 1 : ℕ) : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun m => by positivity)) _ mean_inversions_subquadratic
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by exact_mod_cast hm))
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (by omega : m ≤ 2 * m + 1)

/-- The uniform random square permuton of a uniquely sorted 231-avoiding
permutation of length `2m+1` converges in probability to the diagonal law. -/
theorem uniform_231_diagonal :
    ∀ V ∈ 𝓝 (Empirical.graphLaw Empirical.diagonal), Tendsto
      (fun m : ℕ => (Empirical.uniformLaw (family (2 * m + 1)) (family_nonempty m)).toMeasure.real
        {p | Empirical.squarePermuton p ∉ V}) atTop (𝓝 0) :=
  conditional_diagonal mean_inversions_over_length_sq

end Unique231.Defant
