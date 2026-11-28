module

public import Chain231
public import CoefficientBound
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-! The generalized-binomial input to Lagrange inversion for the physical
inversion moment at size 2m+1. -/

@[expose] public section
noncomputable section
namespace Unique231.MomentInput
open PowerSeries CoefficientBound

abbrev R := PowerSeries ℝ

private def positiveFactor : R := binomialSeries ℝ (7/2 : ℝ)
private def negativeFactor : R := rescale (-3) (binomialSeries ℝ (-1/2 : ℝ))

private theorem rescale_constant (a c : ℝ) : rescale a (C c) = C c := by
  ext n
  cases n <;> simp [coeff_rescale,coeff_C]

private theorem rescale_constantTerm (a : ℝ) (p : R) : constantCoeff (rescale a p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
  simp

private theorem input_formula :
    momentInput = C (1/2 : ℝ)*(positiveFactor*negativeFactor-(1+X)^3) := by
  have hc : binomialSeries ℝ (3 : ℝ) = (1+X)^3 := binomialSeries_nat 3
  simp only [momentInput,rescaledInput,positiveFactor,negativeFactor,map_mul,map_sub,
    rescale_rescale,rescale_constant]
  norm_num [rescale_one,hc]

private theorem positive_square : positiveFactor^2 = (1+X)^7 := by
  rw [positiveFactor,pow_two,← binomialSeries_add]
  convert binomialSeries_nat (A := ℝ) (R := ℝ) 7 using 2
  norm_num

private theorem negative_square : (1-3*X)*negativeFactor^2 = 1 := by
  have hh : (1+(X : R))*(binomialSeries ℝ (-1/2 : ℝ))^2 = 1 := by
    have h1 : binomialSeries ℝ (1 : ℝ) = 1+X := by simpa using binomialSeries_nat (A := ℝ) (R := ℝ) 1
    rw [← h1,pow_two,← binomialSeries_add,← binomialSeries_add]
    norm_num [binomialSeries_zero]
  have h := congrArg (rescale (-3 : ℝ)) hh
  simp only [map_mul,map_one,map_add,rescale_X,map_pow,map_neg,map_ofNat] at h
  unfold negativeFactor
  convert h using 2
  ring

/-- Polynomial identity for the generalized binomial input before substitution. -/
theorem input_square : (1-3*X)*(2*momentInput+(1+X)^3)^2 = (1+X)^7 := by
  have hhalf : (2:R)*C (1/2 : ℝ) = 1 := by
    rw [← map_ofNat (PowerSeries.C : ℝ →+* R) (ofNat(2)),← map_mul]
    norm_num
  have ht : 2*momentInput+(1+X)^3=positiveFactor*negativeFactor := by
    rw [input_formula,← mul_assoc,hhalf,one_mul]
    ring
  rw [ht]
  calc
    _ = positiveFactor^2*((1-3*X)*negativeFactor^2) := by ring
    _ = (1+X)^7 := by rw [negative_square,positive_square,mul_one]

theorem input_zero : constantCoeff momentInput=0 := by
  rw [input_formula]
  simp [positiveFactor,negativeFactor,rescale_constantTerm]

/-- The zero-constant-term solution of the physical square identity is
precisely the substituted binomial input. -/
theorem identify {W M : R} (hW : constantCoeff W=0) (hM : constantCoeff M=0)
    (he : (1-3*W)*(2*M+(1+W)^3)^2=(1+W)^7) :
    M = momentInput.subst W := by
  let H := PowerSeries.substAlgHom (R := ℝ) (HasSubst.of_constantCoeff_zero' hW)
  have hX : H X = W := substAlgHom_X _
  have hF : H momentInput = momentInput.subst W :=
    congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero' hW)) momentInput
  have h := congrArg H input_square
  simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,map_one,hX,hF] at h
  have h0 : constantCoeff (momentInput.subst W)=0 :=
    constantCoeff_subst_eq_zero hW momentInput input_zero
  have hden : (1-3*W) ≠ 0 := by
    intro hle
    have hh := congrArg constantCoeff hle
    simp [hW] at hh
  have hh := mul_left_cancel₀ hden (he.trans h.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh | hh
  · have hn : (2:R) ≠ 0 := by
      intro e
      have he : (2 : ℝ)=0 := by simpa only [map_ofNat,map_zero] using congrArg constantCoeff e
      norm_num at he
    apply mul_left_cancel₀ hn
    linear_combination hh
  · have hc := congrArg constantCoeff hh
    norm_num [map_ofNat,hM,hW,h0] at hc

/-- Real lift of the physical quartic branch in the semilength variable. -/
abbrev realMap : Critical.S →+* R := PowerSeries.map (algebraMap ℚ ℝ)
abbrev W : R := realMap OddSeries.W
abbrev M : R := realMap OddSeries.moment

theorem quartic : W = X*(1+W)^4 := by
  simpa [W,realMap,map_X] using congrArg realMap OddSeries.quartic

theorem coeff_physical (m : ℕ) : coeff m M = (Defant.inversionTotal (2*m+1) : ℝ) := by
  simp [M,realMap,coeff_map]

/-- The physical inversion series at odd sizes is the binomial input composed
with the canonical quartic series, over the same field as the estimates. -/
theorem physical_composition : M = momentInput.subst W := by
  apply identify
  · simpa using congrArg constantCoeff quartic
  · rw [← coeff_zero_eq_constantCoeff_apply,M,realMap,coeff_map,
        coeff_zero_eq_constantCoeff_apply,OddSeries.moment_zero,map_zero]
  · simpa only [M,W,map_mul,map_sub,map_ofNat,map_pow,map_add,map_one] using
      congrArg realMap OddSeries.moment_square

end Unique231.MomentInput
