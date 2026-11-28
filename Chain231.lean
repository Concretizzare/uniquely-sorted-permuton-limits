module

public import Critical231
public import Lagrange231
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-! Odd lengths and the variable change `t = z²` for the physical family. -/

@[expose] public section
noncomputable section

namespace Unique231.OddSeries

open Critical PowerSeries

/-- Counting and total inversions at length `2m+1`, recorded in degree `m`. -/
def count : S := mk fun m => ((Defant.family (2*m+1)).card : ℚ)
def moment : S := mk fun m => (Defant.inversionTotal (2*m+1) : ℚ)

@[simp] theorem coeff_count (m : ℕ) :
    coeff m count = ((Defant.family (2*m+1)).card : ℚ) := coeff_mk ..

@[simp] theorem coeff_moment (m : ℕ) :
    coeff m moment = (Defant.inversionTotal (2*m+1) : ℚ) := coeff_mk ..

private theorem family_empty_of_even {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    Defant.family n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rw [Defant.family_eq_reading hn] at hp
  have hl := Defant.accepted_saturates_descents (Finset.mem_filter.mp hp).2.2
  simp only [Defant.word, List.length_ofFn] at hl
  omega

abbrev doubleDegree : S →ₐ[ℚ] S := expand 2 (by decide)

theorem doubleDegree_injective : Function.Injective doubleDegree := by
  intro a b h
  ext n
  simpa only [doubleDegree, coeff_expand_mul] using congrArg (coeff (2*n)) h

private theorem reconstruct {a b : S} (h₀ : coeff 0 a = 0)
    (he : ∀ n : ℕ, 0 < n → 2 ∣ n → coeff n a = 0)
    (ho : ∀ m : ℕ, coeff (2*m+1) a = coeff m b) :
    a = X * doubleDegree b := by
  ext n
  cases n with
  | zero => simpa using h₀
  | succ k =>
    rw [coeff_succ_X_mul]
    by_cases hk : 2 ∣ k
    · obtain ⟨m,rfl⟩ := hk
      simpa only [doubleDegree, coeff_expand_mul] using ho m
    · rw [coeff_expand_of_not_dvd 2 (by decide) b hk, he _ (by omega) (by omega)]

theorem physical_count : f = X * doubleDegree count := by
  apply reconstruct
  · simp [f, Defant.physicalCountSeries]
  · intro n hn h
    simp [f, Defant.physicalCountSeries, family_empty_of_even hn h]
  · intro m
    simp [f, Defant.physicalCountSeries]

theorem physical_moment : g = X * doubleDegree moment := by
  apply reconstruct
  · simp [g, Defant.physicalMomentSeries]
  · intro n hn h
    simp [g, Defant.physicalMomentSeries, Defant.inversionTotal, family_empty_of_even hn h]
  · intro m
    simp [g, Defant.physicalMomentSeries]

/-- Extract the even coefficients of a series in the original size variable. -/
def evenPart (a : S) : S := mk fun m => coeff (2 * m) a

private theorem recover_even {a : S} (ha : evalNegHom a = a) :
    doubleDegree (evenPart a) = a := by
  ext n
  by_cases h : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h
    simp [doubleDegree, evenPart]
  · rw [coeff_expand_of_not_dvd 2 (by decide) _ h]
    have hn : Odd n := ⟨n / 2, by omega⟩
    have e := congrArg (coeff n) ha
    simp only [evalNegHom, coeff_rescale, hn.neg_one_pow, neg_one_mul] at e
    linarith

/-- The quartic branch in the variable `t = z²`. -/
def W : S := evenPart (U^2)

/-- The discriminant square root in the variable `t = z²`. -/
def root : S := evenPart r

private theorem quartic_even : evalNegHom (U^2) = U^2 := by
  apply Series.quartic_branch_unique (x := X^2) (by simp) _ physical_first_moment.1
  have h := congrArg evalNegHom physical_first_moment.1
  simpa only [map_mul, map_pow, map_one, map_add, evalNegHom_X, neg_sq] using h

theorem expand_W : doubleDegree W = U^2 := recover_even quartic_even

theorem quartic : W = X * (1+W)^4 := by
  apply doubleDegree_injective
  simpa only [map_mul, map_pow, map_one, map_add, expand_X, expand_W] using
    (show U^2 = X^2 * (1+U^2)^4 from physical_first_moment.1)

private theorem root_even : evalNegHom r = r := by
  have hD : (1+U^2)*r^2 = 1-3*U^2 := critical_values.2.1 ▸ discriminant
  have hY : (1+U^2 : S) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [U_zero] at hc
  have h := congrArg evalNegHom hD
  simp only [map_mul, map_add, map_one, map_sub, map_ofNat, quartic_even] at h
  rw [map_pow] at h
  have hs : evalNegHom r ^ 2 = r^2 := mul_left_cancel₀ hY (h.trans hD.symm)
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right ?_
  intro he
  have hc := congrArg (coeff 0) he
  norm_num [evalNegHom, discriminant_zero] at hc

theorem expand_root : doubleDegree root = r := recover_even root_even

theorem root_zero : constantCoeff root = 1 := by
  simpa only [doubleDegree, constantCoeff_expand,discriminant_zero] using
    congrArg constantCoeff expand_root

theorem discriminant_eq : (1+W)*root^2 = 1-3*W := by
  apply doubleDegree_injective
  simpa only [map_mul, map_add, map_one, map_sub, map_ofNat, map_pow, expand_W, expand_root,
    ← critical_values.2.1] using discriminant

private theorem expand_count : doubleDegree count = tail f :=
  mul_left_cancel₀ PowerSeries.X_ne_zero (physical_count.symm.trans physical_shift.1)

private theorem expand_moment : doubleDegree moment = tail g :=
  mul_left_cancel₀ PowerSeries.X_ne_zero (physical_moment.symm.trans physical_shift.2)

theorem count_eq : count = (1+W)^2*(1-W) := by
  apply doubleDegree_injective
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, expand_W, expand_count] using
    physical_first_moment.2.1

/-- Exact cardinality of the physical family, valid also at length one. -/
theorem family_card_formula (m : ℕ) :
    ((Defant.family (2*m+1)).card : ℝ) =
      2 * ((4*m+1).choose (m+1) : ℝ) / ((3*(m : ℝ)+1)*(3*(m : ℝ)+2)) := by
  have h := Lagrange.coeff_quartic_count quartic m
  rw [← count_eq, coeff_count] at h
  simpa only [map_div₀, map_mul, map_add, map_natCast, map_one, map_ofNat] using
    congrArg (Rat.castHom ℝ) h

theorem moment_eq : 2*root*moment = (1+W)^3*(1-root) := by
  apply doubleDegree_injective
  simpa only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, expand_W, expand_root,
    ← critical_values.2.1, expand_moment] using physical_first_moment.2.2

/-- The compressed physical moment is the branch with zero constant term. -/
theorem moment_zero : constantCoeff moment = 0 := by
  simpa only [doubleDegree, constantCoeff_expand, physical_moment_zero] using
    congrArg constantCoeff expand_moment

theorem moment_square : (1-3*W)*(2*moment+(1+W)^3)^2 = (1+W)^7 := by
  apply doubleDegree_injective
  simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, expand_W, expand_moment] using
    physical_moment_square

end Unique231.OddSeries
