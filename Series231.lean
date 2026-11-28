module

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! The algebra of the specialized kernel and first moment in `diagonal-limit.tex`.
The hypotheses are the equations after specialization at the kernel root. -/

@[expose] public section

namespace Unique231.Series

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Eliminate the kernel equations `P = P_y = P_u = 0`. -/
theorem eliminate_kernel {z u y f : R} (hz : z ≠ 0)
    (hp : z * y ^ 2 - (u + z + z * f * u - z * u ^ 2) * y + u = 0)
    (hpy : 2 * z * y - (u + z + z * f * u - z * u ^ 2) = 0)
    (hpu : 1 - (1 + z * f - 2 * z * u) * y = 0) :
    u = z * y ^ 2 ∧ y = 1 + u ^ 2 ∧ f = u * (1 - u ^ 2) := by
  have hu : u = z * y ^ 2 := by linear_combination hp - y * hpy
  have hy_ne : y ≠ 0 := by
    intro hy
    simp [hy] at hpu
  have hzy := mul_ne_zero hz hy_ne
  have hy_mul : z * y * (y - (1 + u ^ 2)) = 0 := by
    linear_combination y * hpy - u * hpu + hu
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hy_mul).resolve_left hzy)
  have hf_mul : z * y * (f - u * (1 - u ^ 2)) = 0 := by
    calc
      _ = 1 - y + z * u * y * (1 + u ^ 2) := by linear_combination -hpu
      _ = -(u ^ 2) + z * u * y * y := by
        rw [← hy]
        linear_combination -hy
      _ = 0 := by linear_combination -u * hu
  exact ⟨hu, hy, sub_eq_zero.mp ((mul_eq_zero.mp hf_mul).resolve_left hzy)⟩

/-- With `t = z²`, `W = U²` and `f = zT`, the kernel gives the two counting equations. -/
theorem enumeration_from_kernel {z u y f T : R} (hz : z ≠ 0)
    (hp : z * y ^ 2 - (u + z + z * f * u - z * u ^ 2) * y + u = 0)
    (hpy : 2 * z * y - (u + z + z * f * u - z * u ^ 2) = 0)
    (hpu : 1 - (1 + z * f - 2 * z * u) * y = 0)
    (hf : f = z * T) :
    u ^ 2 = z ^ 2 * (1 + u ^ 2) ^ 4 ∧ T = (1 + u ^ 2) ^ 2 * (1 - u ^ 2) := by
  obtain ⟨hu, hy, hk⟩ := eliminate_kernel hz hp hpy hpu
  rw [hy] at hu
  constructor
  · linear_combination (u + z * (1 + u ^ 2) ^ 2) * hu
  · have hzT : z * (T - (1 + u ^ 2) ^ 2 * (1 - u ^ 2)) = 0 := by
      linear_combination hk - hf + (1 - u ^ 2) * hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzT).resolve_left hz)

/-- The specialized first moment for `231`. Here `B` is `F_u(z,U)`, `q` is
`F_z(z,U)`, `d` is `U'`, and `r` is the square root with constant term one.
The branch condition holds for formal series over `ℚ`: its left side is the sum
of two series with constant term one. The conclusion is the formula for `S`
after clearing the denominator. -/
theorem inversions_from_kernel {z u y B q d r g S : R}
    (hu : u = z * y ^ 2) (hy : y = 1 + u ^ 2) (hu_ne : u ≠ 0)
    (hB : z * y * B ^ 2 - B + z * y ^ 2 = 0)
    (hq : q = (2 * u - B) * d) (hd : (1 - 3 * u ^ 2) * d = y ^ 3)
    (hr : y * r ^ 2 = 1 - 3 * u ^ 2) (hbranch : 1 - 2 * z * y * B + r ≠ 0)
    (hg : g * y ^ 2 = (y - 1) * q) (hS : g = z * S) :
    2 * r * S = y ^ 3 * (1 - r) := by
  have hy_ne : y ≠ 0 := by
    intro h
    exact hu_ne (by simp [hu, h])
  have hfactor :
      y * ((1 - 2 * z * y * B - r) * (1 - 2 * z * y * B + r)) = 0 := by
    linear_combination (4 * z * y ^ 2) * hB + hy - hr + 4 * (u + z * y ^ 2) * hu
  have hroot : 1 - 2 * z * y * B = r := by
    have hprod := (mul_eq_zero.mp hfactor).resolve_left hy_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hbranch)
  have hsmall : 2 * u * B = y * (1 - r) := by
    linear_combination 2 * B * hu - y * hroot
  have hSq_mul : u * (S - u * q) = 0 := by
    linear_combination hg - y ^ 2 * hS + (S * hu) + q * hy
  have hSq := sub_eq_zero.mp ((mul_eq_zero.mp hSq_mul).resolve_left hu_ne)
  have hprod : 2 * u * (2 * u - B) = y * r * (1 - r) := by
    linear_combination -hsmall - hy + hr
  rw [hSq, hq]
  calc
    _ = r * (2 * u * (2 * u - B)) * d := by ring
    _ = r * (y * r * (1 - r)) * d := by rw [hprod]
    _ = y ^ 3 * (1 - r) := by
      linear_combination (1 - r) * (d * hr + hd)

/-- Application to rational formal power series. The variable `X` is `z`,
so the first two conclusions use `t = z²` and `W = U²`. -/
theorem power_series_from_kernel {u y f T B q d r g S : PowerSeries ℚ}
    (hp : PowerSeries.X * y ^ 2 -
      (u + PowerSeries.X + PowerSeries.X * f * u - PowerSeries.X * u ^ 2) * y + u = 0)
    (hpy : 2 * PowerSeries.X * y -
      (u + PowerSeries.X + PowerSeries.X * f * u - PowerSeries.X * u ^ 2) = 0)
    (hpu : 1 - (1 + PowerSeries.X * f - 2 * PowerSeries.X * u) * y = 0)
    (hf : f = PowerSeries.X * T)
    (hB : PowerSeries.X * y * B ^ 2 - B + PowerSeries.X * y ^ 2 = 0)
    (hq : q = (2 * u - B) * d) (hd : (1 - 3 * u ^ 2) * d = y ^ 3)
    (hr : y * r ^ 2 = 1 - 3 * u ^ 2) (hr₀ : PowerSeries.constantCoeff r = 1)
    (hg : g * y ^ 2 = (y - 1) * q) (hS : g = PowerSeries.X * S) :
    u ^ 2 = PowerSeries.X ^ 2 * (1 + u ^ 2) ^ 4 ∧
      T = (1 + u ^ 2) ^ 2 * (1 - u ^ 2) ∧ 2 * r * S = y ^ 3 * (1 - r) := by
  have hz : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  obtain ⟨hu, hy, _⟩ := eliminate_kernel hz hp hpy hpu
  have hy_ne : y ≠ 0 := by
    intro h
    simp [h] at hpu
  have hu_ne : u ≠ 0 := by
    rw [hu]
    exact mul_ne_zero hz (pow_ne_zero _ hy_ne)
  have hbranch : 1 - 2 * PowerSeries.X * y * B + r ≠ 0 := by
    intro h
    have h₂ : (2 : ℚ) = 0 := by
      simpa [hr₀, one_add_one_eq_two] using congrArg PowerSeries.constantCoeff h
    exact (by decide : (2 : ℚ) ≠ 0) h₂
  obtain ⟨hW, hT⟩ := enumeration_from_kernel hz hp hpy hpu hf
  exact ⟨hW, hT, inversions_from_kernel hu hy hu_ne hB hq hd hr hbranch hg hS⟩

/-- The quartic equation determines a unique formal branch whenever the size
variable has zero constant coefficient. -/
theorem quartic_branch_unique {x w₁ w₂ : PowerSeries ℚ}
    (hx : PowerSeries.constantCoeff x = 0)
    (hw₁ : w₁ = x * (1 + w₁) ^ 4) (hw₂ : w₂ = x * (1 + w₂) ^ 4) : w₁ = w₂ := by
  let c := (1 + w₁ + (1 + w₂)) * ((1 + w₁) ^ 2 + (1 + w₂) ^ 2)
  have hprod : (w₁ - w₂) * (1 - x * c) = 0 := by
    dsimp [c]
    linear_combination hw₁ - hw₂
  have hc : 1 - x * c ≠ 0 := by
    intro h
    simpa [hx] using congrArg PowerSeries.constantCoeff h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hc)

end Unique231.Series
