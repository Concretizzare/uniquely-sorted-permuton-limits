module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Coefficient extraction on the quartic branch of the 231 enumeration.
Put `C = 1 + W`. The quartic equation gives `C^(k+1) = C^k + X*C^(k+4)`.
Pascal's identity gives the same recurrence for the ballot-number differences.
Induction on the degree and then the exponent identifies the two arrays. -/

@[expose] public section

open Finset PowerSeries

namespace Unique231.Lagrange

variable {K : Type*} [Field K] [CharZero K]

/-- The ballot-number difference for the powers of the quartic branch. -/
private def ballot : ℕ → ℕ → K
  | 0, _ => 1
  | n + 1, k =>
    ((4 * n + k + 3).choose (n + 1) : K) - 3 * ((4 * n + k + 3).choose n : K)

private theorem ballot_scaled (n k : ℕ) :
    (4 * (n : K) + k) * ballot n k = k * ((4 * n + k).choose n : K) := by
  cases n with
  | zero => simp [ballot]
  | succ n =>
    let t := 4 * n + k + 3
    have hn : t - n = 3 * n + k + 3 := by dsimp [t]; omega
    have h := congrArg (fun j : ℕ => (j : K)) (Nat.choose_succ_right_eq t n)
    rw [hn] at h
    push_cast at h
    rw [show 4 * (n + 1) + k = t + 1 by dsimp [t]; omega, Nat.choose_succ_succ']
    change _ * ((t.choose (n + 1) : K) - 3 * (t.choose n : K)) = _
    push_cast
    linear_combination 4 * h

omit [CharZero K] in
private theorem ballot_step (n k : ℕ) :
    ballot (n + 1) (k + 1) = (ballot (n + 1) k : K) + ballot n (k + 4) := by
  cases n with
  | zero => simp [ballot]
  | succ n =>
    let t := 4 * n + k + 7
    simp only [ballot]
    rw [show 4 * (n + 1) + (k + 1) + 3 = t + 1 by dsimp [t]; omega,
      show 4 * (n + 1) + k + 3 = t by dsimp [t]; omega,
      show 4 * n + (k + 4) + 3 = t by dsimp [t]; omega,
      Nat.choose_succ_succ' t (n + 1), Nat.choose_succ_succ' t n]
    push_cast
    ring

private theorem coeff_branch_aux {W : PowerSeries K} (hW : W = X * (1 + W) ^ 4) (n k : ℕ) :
    coeff n ((1 + W) ^ k) = ballot n k := by
  have h₀ : constantCoeff W = 0 := by simpa using congrArg constantCoeff hW
  induction n generalizing k with
  | zero => simp [coeff_zero_eq_constantCoeff, h₀, ballot]
  | succ n ih =>
    induction k with
    | zero =>
      have h := ballot_scaled (K := K) (n + 1) 0
      have hn : 4 * ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 4 * (n + 1) ≠ 0)
      simp only [Nat.cast_zero, add_zero, zero_mul] at h
      rw [pow_zero, coeff_one, ite_eq_right (by omega)]
      exact ((mul_eq_zero.mp h).resolve_left hn).symm
    | succ k ikh =>
      have step : (1 + W) ^ (k + 1) = (1 + W) ^ k + X * (1 + W) ^ (k + 4) := by
        rw [pow_succ, mul_add, mul_one, pow_add]
        linear_combination (1 + W) ^ k * hW
      rw [step, map_add, coeff_succ_X_mul, ikh, ih, ballot_step]

/-- Raney's coefficient identity for the powers of `1 + W`, with denominators cleared. -/
theorem coeff_one_add_pow {W : PowerSeries K} (hW : W = X * (1 + W) ^ 4) (n k : ℕ) :
    (4 * (n : K) + k) * coeff n ((1 + W) ^ k) = k * ((4 * n + k).choose n : K) := by
  rw [coeff_branch_aux hW, ballot_scaled]

/-- The coefficient of a power of `W`, including the vanishing range above the degree. -/
theorem coeff_quartic_pow {W : PowerSeries K} (hW : W = X * (1 + W) ^ 4)
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    coeff m (W ^ k) = if k ≤ m then (k : K) / m * ((4 * m).choose (m - k) : K) else 0 := by
  conv_lhs => rw [hW, mul_pow, ← pow_mul, coeff_X_pow_mul']
  split_ifs with hk
  · have h := coeff_one_add_pow hW (m - k) (4 * k)
    rw [show 4 * (m - k) + 4 * k = 4 * m by omega] at h
    push_cast [Nat.cast_sub hk] at h
    have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm']
    linear_combination h / 4
  · rfl

/-- Lagrange extraction for any outer series on the quartic branch, in positive degree. -/
theorem coeff_subst_quartic {W : PowerSeries K} (hW : W = X * (1 + W) ^ 4)
    (F : PowerSeries K) {m : ℕ} (hm : 0 < m) :
    coeff m (F.subst W) =
      ∑ k ∈ range (m + 1), (k : K) / m * ((4 * m).choose (m - k) : K) * coeff k F := by
  have h₀ : constantCoeff W = 0 := by simpa using congrArg constantCoeff hW
  rw [coeff_subst' (.of_constantCoeff_zero' h₀),
    finsum_eq_sum_of_support_subset (s := range (m + 1))]
  · apply sum_congr rfl
    intro k hk
    rw [coeff_quartic_pow hW hm, ite_eq_left (by simpa using hk), smul_eq_mul, mul_comm]
  · intro k hk
    by_contra hc
    have hkm : ¬ k ≤ m := by simpa using hc
    exact hk (by simp [coeff_quartic_pow hW hm, hkm])

private theorem nat_linear_ne_zero (a n b : ℕ) (hb : 0 < b) :
    (a : K) * n + b ≠ 0 := by
  exact_mod_cast (Nat.add_pos_right (a * n) hb).ne'

/-- Exact coefficients of the counting series obtained from the quartic kernel. -/
theorem coeff_quartic_count {W : PowerSeries K} (hW : W = X * (1 + W) ^ 4) (m : ℕ) :
    coeff m ((1 + W) ^ 2 * (1 - W)) =
      2 * ((4 * m + 1).choose (m + 1) : K) / ((3 * (m : K) + 1) * (3 * (m : K) + 2)) := by
  have choose_step (j : ℕ) :
      ((4 * m + j + 1).choose m : K) * (3 * (m : K) + j + 1) =
        ((4 * m + j).choose m : K) * (4 * (m : K) + j + 1) := by
    have h := congrArg (fun t : ℕ => (t : K)) (Nat.choose_mul_succ_eq (4 * m + j) m)
    rw [show 4 * m + j + 1 - m = 3 * m + j + 1 by omega] at h
    push_cast at h
    exact h.symm
  have coeff_step (j : ℕ) :
      coeff m ((1 + W) ^ (j + 1)) * (3 * (m : K) + j + 1) =
        (j + 1) * ((4 * m + j).choose m : K) := by
    have h := coeff_one_add_pow hW m (j + 1)
    rw [← Nat.add_assoc] at h
    push_cast at h
    apply mul_left_cancel₀ (show 4 * (m : K) + j + 1 ≠ 0 by exact_mod_cast (by omega : 4 * m + j + 1 ≠ 0))
    linear_combination (3 * (m : K) + j + 1) * h + (j + 1) * choose_step j
  have hbase := congrArg (fun t : ℕ => (t : K)) (Nat.choose_succ_right_eq (4 * m + 1) m)
  rw [show 4 * m + 1 - m = 3 * m + 1 by omega] at hbase
  push_cast at hbase
  have h₂ := coeff_step 1
  have h₃ := coeff_step 2
  have hc := choose_step 1
  norm_num at h₂ h₃ hc
  have formula : (1 + W) ^ 2 * (1 - W) = (1 + W) ^ 2 + (1 + W) ^ 2 - (1 + W) ^ 3 := by ring
  rw [formula, map_sub, map_add]
  have hn (b : ℕ) (hb : 0 < b) : 3 * (m : K) + b ≠ 0 := by
    simpa using nat_linear_ne_zero (K := K) 3 m b hb
  apply (eq_div_iff (mul_ne_zero (by simpa using hn 1 (by decide))
    (by simpa using hn 2 (by decide)))).2
  apply mul_left_cancel₀ (show 3 * (m : K) + 3 ≠ 0 by simpa using hn 3 (by decide))
  linear_combination
    2 * (3 * (m : K) + 3) * (3 * m + 1) * h₂ - (3 * (m : K) + 1) * (3 * m + 2) * h₃ -
      3 * (3 * (m : K) + 1) * hc - 6 * hbase

end Unique231.Lagrange
