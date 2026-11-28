module

public import Defant231
public import Series231
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic

/-! Critical specialization of the physical catalytic identities for the pattern 231. -/

@[expose] public section
noncomputable section
namespace Unique231.Critical
open PowerSeries
open scoped WithPiTopology

abbrev S := PowerSeries ℚ
abbrev P := Polynomial ℚ
abbrev Biv := PowerSeries P

def peval (a : S) : P →+* S := Polynomial.eval₂RingHom PowerSeries.C a

/-- Each coefficient in the size variable is a polynomial in the catalytic
variable. Consequently every formal power series can be substituted for it;
the size variable is evaluated at the topologically nilpotent variable X. -/
def spec (a : S) : Biv →+* S := by
  letI : UniformSpace P := ⊥
  letI : UniformSpace ℚ := ⊥
  exact PowerSeries.eval₂Hom (φ := peval a) continuous_of_discreteTopology PowerSeries.HasEval.X

@[simp] theorem spec_C (a : S) (p : P) : spec a (C p) = peval a p := by
  simp [spec,PowerSeries.coe_eval₂Hom]

@[simp] theorem spec_X (a : S) : spec a X = X := by
  simp [spec,PowerSeries.coe_eval₂Hom]

@[simp] theorem peval_X (a : S) : peval a Polynomial.X = a := by simp [peval]
@[simp] theorem peval_C (a : S) (r : ℚ) : peval a (Polynomial.C r) = C r := by simp [peval]


/-- Equality modulo the first `k` size coefficients. -/
def Agree (k : Nat) (a b : S) : Prop := ∀ j < k, coeff j a = coeff j b

private theorem Agree.add {k : Nat} {a b c d : S} (h : Agree k a b) (j : Agree k c d) :
    Agree k (a+c) (b+d) := by intro i hi; simp [h i hi,j i hi]

private theorem Agree.sub {k : Nat} {a b c d : S} (h : Agree k a b) (j : Agree k c d) :
    Agree k (a-c) (b-d) := by intro i hi; simp [h i hi,j i hi]

private theorem Agree.mul {k : Nat} {a b c d : S} (h : Agree k a b) (j : Agree k c d) :
    Agree k (a*c) (b*d) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨p,q⟩ hp
  have hsum := Finset.mem_antidiagonal.mp hp
  dsimp at hsum ⊢
  rw [h p (by omega), j q (by omega)]

private theorem Agree.refl (k : Nat) (a : S) : Agree k a a := fun _ _ => rfl

private theorem Agree.pow {k : Nat} {a b : S} (h : Agree k a b) (n : Nat) :
    Agree k (a^n) (b^n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih => simpa [pow_succ] using ih.mul h

private theorem Agree.X_mul {k : Nat} {a b : S} (h : Agree k a b) :
    Agree (k+1) (X*a) (X*b) := by
  intro j hj
  cases j with
  | zero => simp
  | succ j => simpa only [coeff_succ_X_mul] using h j (by omega)

private theorem peval_congr {k : Nat} {a b : S} (h : Agree k a b) (p : P) :
    Agree k (peval a p) (peval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simpa using (Agree.refl k (C r)).mul (h.pow n)

def tail {R : Type*} [Semiring R] (p : PowerSeries R) : PowerSeries R :=
  mk fun n => coeff (n+1) p

private theorem head_tail {R : Type*} [CommSemiring R] (p : PowerSeries R) :
    p = C (coeff 0 p) + X * tail p := by
  ext i
  cases i with
  | zero => simp
  | succ i => simp [tail,coeff_succ_X_mul]

/-- A change at order at least `k` in the critical argument affects only
orders at least `k` in the substituted series. -/
theorem spec_congr {k : Nat} {a b : S} (h : Agree k a b) (f : Biv) :
    Agree k (spec a f) (spec b f) := by
  induction k generalizing f with
  | zero => intro i hi; omega
  | succ k ih =>
    have hl : Agree k a b := fun i hi => h i (by omega)
    rw [head_tail f,map_add,map_add,map_mul,map_mul,spec_C,spec_C,spec_X,spec_X]
    exact (peval_congr h _).add ((ih hl _).X_mul)

private theorem spec_lift (a : S) (f : S) : spec a (PowerSeries.map Polynomial.C f) = f := by
  ext n
  induction n generalizing f with
  | zero =>
    conv_lhs => rw [head_tail f]
    simp [PowerSeries.map_C,PowerSeries.map_X]
  | succ n ih =>
    conv_lhs => rw [head_tail f]
    simpa [PowerSeries.map_C,PowerSeries.map_X,coeff_succ_X_mul,tail] using ih (tail f)


abbrev F : Biv := Defant.countSeries Polynomial.X
abbrev G : Biv := Defant.momentSeries Polynomial.X
abbrev f : S := Defant.physicalCountSeries
abbrev g : S := Defant.physicalMomentSeries

theorem count_lift : PowerSeries.map Polynomial.C f = (Defant.physicalCountSeries : Biv) := by
  ext n
  simp only [PowerSeries.coeff_map,Defant.physicalCountSeries,coeff_mk]
  split <;> simp

theorem moment_lift : PowerSeries.map Polynomial.C g = (Defant.physicalMomentSeries : Biv) := by
  ext n
  simp only [PowerSeries.coeff_map,Defant.physicalMomentSeries,coeff_mk]
  split <;> simp

@[simp] theorem spec_f (a : S) : spec a Defant.physicalCountSeries = f := by
  rw [← count_lift,spec_lift]

@[simp] theorem spec_g (a : S) : spec a Defant.physicalMomentSeries = g := by
  rw [← moment_lift,spec_lift]

def rootStep (a : S) : S := X * (2 * spec a F - 1 - f*a + a^2)

private theorem rootStep_contracts {n : Nat} {a b : S} (h : Agree n a b) :
    Agree (n+1) (rootStep a) (rootStep b) := by
  apply Agree.X_mul
  exact (((((Agree.refl _ _).mul (spec_congr h F)).sub (.refl _ _)).sub
    ((Agree.refl _ f).mul h)).add (h.pow 2))

def approximant : Nat → S
  | 0 => 0
  | n+1 => rootStep (approximant n)

private theorem approximants_agree (n k : Nat) : Agree n (approximant n) (approximant (n+k)) := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    exact rootStep_contracts ih

/-- The critical branch, constructed from the actual physical kernel. -/
def U : S := mk fun j => coeff j (approximant (j+1))

private theorem U_agrees (n : Nat) : Agree n U (approximant n) := by
  intro j hj
  have H := approximants_agree (j+1) (n-(j+1)) j (by omega)
  simpa [U,show j+1+(n-(j+1))=n by omega] using H

theorem U_fixed : U = rootStep U := by
  ext n
  simpa only [U,coeff_mk,approximant] using (rootStep_contracts (U_agrees n) n (by omega)).symm

theorem root_unique (a : S) (ha : a = rootStep a) : a = U := by
  have h (n : Nat) : Agree n a U := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih => simpa only [← ha,← U_fixed] using rootStep_contracts ih
  ext n
  exact h (n+1) n (by omega)

theorem U_zero : constantCoeff U = 0 := by
  rw [U_fixed,rootStep,map_mul,constantCoeff_X,zero_mul]

abbrev Y : S := spec U F
abbrev q : S := spec U (derivative F)

theorem critical_P :
    X * Y^2 - (U+X+X*f*U-X*U^2)*Y + U = 0 := by
  have h := congrArg (spec U) (Defant.physical_kernel_identities (K := P) Polynomial.X).1
  simpa [Y,F] using h

theorem critical_Py : 2*X*Y - (U+X+X*f*U-X*U^2) = 0 := by
  have h := U_fixed
  unfold rootStep at h
  unfold Y
  linear_combination -h

theorem critical_marked :
    ((U+X+X*f*U-X*U^2)-2*X*Y)*spec U G + X*U*g*Y -
      X*(Y+U^2-1-U*f)*(X*q) = 0 := by
  have h := congrArg (spec U) (Defant.physical_kernel_identities (K := P) Polynomial.X).2
  simpa [Y,F,G,q, map_ofNat] using h



/-- Formal partial derivative in the polynomial catalytic variable. -/
def du (p : Biv) : Biv := mk fun i => (coeff i p).derivative

@[simp] theorem du_add (p q : Biv) : du (p+q)=du p+du q := by ext; simp [du]
@[simp] theorem du_sub (p q : Biv) : du (p-q)=du p-du q := by ext; simp [du]
@[simp] theorem du_zero : du 0=0 := by ext; simp [du]

@[simp] theorem du_mul (p q : Biv) : du (p*q)=du p*q+p*du q := by
  ext n
  simp only [du,coeff_mk,coeff_mul,map_add,Polynomial.derivative_sum,Polynomial.derivative_mul,
    Finset.sum_add_distrib]

@[simp] theorem du_C (p : P) : du (C p) = C p.derivative := by
  ext i
  by_cases hi : i=0 <;> simp [du,coeff_C,hi]

@[simp] theorem du_one : du 1=0 := by
  simpa only [map_one,Polynomial.derivative_one,map_zero] using (du_C (1:P))
@[simp] theorem du_two : du 2=0 := by rw [← one_add_one_eq_two,du_add,du_one,zero_add]
@[simp] theorem du_X : du X=0 := by ext i; by_cases h : i=1 <;> simp [du,coeff_X,h]
@[simp] theorem du_square (p : Biv) : du (p^2)=2*p*du p := by rw [pow_two,du_mul];ring
theorem du_lift (p : S) : du (PowerSeries.map Polynomial.C p)=0 := by ext i; simp [du]

abbrev ff : Biv := Defant.physicalCountSeries
abbrev v : Biv := C Polynomial.X
abbrev kernelNumerator : Biv := v+X+X*ff*v-X*v^2
abbrev kernelU : Biv := 1+X*ff-2*X*v

@[simp] theorem du_ff : du ff=0 := by rw [ff,← count_lift,du_lift]
@[simp] theorem du_v : du v=1 := by simp [v]
@[simp] theorem du_numerator : du kernelNumerator = kernelU := by
  simp only [kernelNumerator,kernelU,du_add,du_sub,du_mul,du_X,du_v,du_ff,du_square]
  ring
@[simp] theorem du_kernelU : du kernelU = -(2*X) := by simp [kernelU]

theorem partial_kernel : (2*X*F-kernelNumerator)*du F + 1 - kernelU*F = 0 := by
  have hp : X*F^2 - kernelNumerator*F + v = 0 :=
    (Defant.physical_kernel_identities (K := P) Polynomial.X).1
  have hd := congrArg du hp
  simp only [du_add,du_zero,du_sub,du_mul,du_X,du_square,du_ff,du_v] at hd
  linear_combination hd

theorem second_partial_kernel : (2*X*F-kernelNumerator)*du (du F) +
    2*X*(du F)^2 - 2*kernelU*du F + 2*X*F = 0 := by
  have hd := congrArg du partial_kernel
  simp only [du_add,du_zero,du_sub,du_mul,du_X,du_two,du_one,du_square,du_v,du_ff] at hd
  linear_combination hd

abbrev B : S := spec U (du F)

theorem critical_Pu : 1-(1+X*f-2*X*U)*Y=0 := by
  have h := congrArg (spec U) partial_kernel
  simp [kernelNumerator,kernelU,v,ff,map_ofNat,critical_Py] at h
  exact h

theorem critical_values : U = X*Y^2 ∧ Y = 1+U^2 ∧ f = U*(1-U^2) :=
  Series.eliminate_kernel PowerSeries.X_ne_zero critical_P critical_Py critical_Pu

theorem critical_B : X*Y*B^2-B+X*Y^2=0 := by
  have h := congrArg (spec U) second_partial_kernel
  simp [kernelNumerator,kernelU,v,ff,map_ofNat,critical_Py] at h
  have ht : 2*(X*Y*B^2-B+X*Y^2)=0 := by
    linear_combination Y*h - 2*B*critical_Pu
  exact (mul_eq_zero.mp ht).resolve_left (by
    intro hh
    have h2 : (2 : ℚ)=0 := by simpa only [map_ofNat,map_zero] using congrArg PowerSeries.constantCoeff hh
    exact (by decide : (2 : ℚ) ≠ 0) h2)


private theorem derivative_peval (a : S) (p : P) :
    derivative (peval a p) = peval a p.derivative * derivative a := by
  exact Derivation.comp_aeval_eq (a := a) derivative p

private def chainError (a : S) (p : Biv) : S :=
  derivative (spec a p) - spec a (derivative p) - spec a (du p)*derivative a

private theorem chainError_tail (a : S) (p : Biv) :
    chainError a p = X * chainError a (tail p) := by
  conv_lhs => rw [head_tail p]
  simp [chainError,Derivation.leibniz,smul_eq_mul,derivative_peval]
  ring

/-- Chain rule along an arbitrary formal critical argument. It follows
coefficient by coefficient from polynomial differentiation and the size shift. -/
theorem derivative_spec (a : S) (p : Biv) :
    derivative (spec a p) = spec a (derivative p) + spec a (du p)*derivative a := by
  have hc (n : Nat) (s : Biv) : coeff n (chainError a s)=0 := by
    induction n generalizing s with
    | zero => rw [chainError_tail]; simp
    | succ n ih => rw [chainError_tail,coeff_succ_X_mul,ih]
  have he : chainError a p = 0 := by ext n; simpa using hc n p
  unfold chainError at he
  linear_combination he

abbrev d : S := derivative U

theorem critical_q : q = (2*U-B)*d := by
  have he := congrArg derivative critical_values.2.1
  change derivative (spec U F) = _ at he
  rw [derivative_spec] at he
  simp only [map_add,PowerSeries.derivative_one,pow_two,Derivation.leibniz,smul_eq_mul] at he
  change spec U (derivative F) = (2*U-spec U (du F))*derivative U
  linear_combination he

theorem critical_d : (1-3*U^2)*d = Y^3 := by
  have e := congrArg derivative critical_values.1
  have ey := congrArg derivative critical_values.2.1
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,derivative_X,map_add,
    PowerSeries.derivative_one,zero_add] at e ey
  rw [ey] at e
  change (1-3*U^2)*derivative U = Y^3
  linear_combination Y*e - (4*U*derivative U)*critical_values.1 - (derivative U)*critical_values.2.1

theorem critical_marked_value : g*Y^2 = (Y-1)*q := by
  have h := critical_marked
  have hn : U ≠ 0 := by
    rw [critical_values.1]
    exact mul_ne_zero PowerSeries.X_ne_zero (pow_ne_zero _ (by
      intro hz
      have hh := critical_Pu
      simp [hz] at hh))
  have hA := congrArg (spec U) (Defant.physical_catalytic_equations (K := P) Polynomial.X).1
  have hL := congrArg (spec U) (Defant.physical_catalytic_equations (K := P) Polynomial.X).2.2.1
  let l := spec U (Defant.leftCountSeries Polynomial.X)
  have hy : Y = 1+X*(l*Y) := by simpa [Y,l,F] using hA
  have hl : Y+U^2 = 1+U*(l+f) := by simpa [Y,l,F,pow_two] using hL
  have hpy := critical_Py
  have hg : X*U*(g*Y-X*l*q)=0 := by
    linear_combination h + spec U G*hpy + X^2*q*hl
  have hg' := (mul_eq_zero.mp hg).resolve_left (mul_ne_zero PowerSeries.X_ne_zero hn)
  linear_combination Y*hg' - q*hy


/-- The discriminant root is obtained from the actual catalytic derivative.
Its choice fixes the constant term, without requiring square-root extraction. -/
def r : S := 1-2*X*Y*B

theorem discriminant : Y*r^2=1-3*U^2 := by
  unfold r
  linear_combination (4*X*Y^2)*critical_B + critical_values.2.1 +
    4*(U+X*Y^2)*critical_values.1

theorem discriminant_zero : constantCoeff r=1 := by simp [r]

theorem physical_shift :
    f = X * tail f ∧ g = X * tail g := by
  have hf : coeff 0 f = 0 := by simp [f,Defant.physicalCountSeries]
  have hg : coeff 0 g = 0 := by simp [g,Defant.physicalMomentSeries]
  exact ⟨by simpa only [hf,map_zero,zero_add] using head_tail f,
    by simpa only [hg,map_zero,zero_add] using head_tail g⟩

/-- In the original size variable z, the true cardinality and inversion
moment series satisfy the quartic enumeration and marked discriminant formula.
No specialization, formal derivative, or boundary assumption is postulated. -/
theorem physical_first_moment :
    U^2 = X^2*(1+U^2)^4 ∧ tail f = (1+U^2)^2*(1-U^2) ∧
    2*r*tail g = Y^3*(1-r) :=
  Series.power_series_from_kernel critical_P critical_Py critical_Pu physical_shift.1
    critical_B critical_q critical_d discriminant discriminant_zero critical_marked_value physical_shift.2

/-- A square-root-free equation for the physical moment; both sides are
expressed using just the quartic branch and its size coefficients. -/
theorem physical_moment_square :
    (1-3*U^2)*(2*tail g+(1+U^2)^3)^2 = (1+U^2)^7 := by
  have h : r*(2*tail g+Y^3) = Y^3 := by
    linear_combination physical_first_moment.2.2
  rw [← critical_values.2.1,← discriminant]
  calc
    _ = Y*(r*(2*tail g+Y^3))^2 := by ring
    _ = Y^7 := by rw [h]; ring

theorem physical_moment_zero : constantCoeff (tail g)=0 := by
  have hy : constantCoeff Y = 1 := by rw [critical_values.2.1];simp [U_zero]
  have h := congrArg constantCoeff physical_first_moment.2.2
  simp [map_ofNat,discriminant_zero,hy] at h
  exact h

end Unique231.Critical
