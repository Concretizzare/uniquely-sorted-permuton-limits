module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic

/-! Coefficient estimates for the split at the maximum in `diagonal-limit.tex`. -/

@[expose] public section

open Finset Filter
open scoped Topology

noncomputable section

namespace Unique231.CoefficientBound

/-- Unnormalized `D_{m,k}`; the cutoff is needed because subtraction in `Nat` truncates. -/
def weight (m k : ℕ) : ℝ :=
  if k ≤ m then 3 ^ k * ((4 * m).choose (m - k) : ℕ) else 0

theorem weight_nonneg (m k : ℕ) : 0 ≤ weight m k := by
  unfold weight
  split <;> positivity

@[simp] theorem weight_zero (m : ℕ) : weight m 0 = ((4 * m).choose m : ℕ) := by
  simp [weight]

@[simp] theorem weight_succ_size (m : ℕ) : weight m (m + 1) = 0 := by
  simp [weight]

/-- Successive binomial weights satisfy the ratio recurrence with denominators cleared. -/
theorem weight_step (m k : ℕ) (hk : k ≤ m) :
    (3 * (m : ℝ) + k + 1) * weight m (k + 1) =
      3 * ((m : ℝ) - k) * weight m k := by
  rcases eq_or_lt_of_le hk with h | h
  · subst k
    simp
  · have h₁ : m - (k + 1) + 1 = m - k := by omega
    have h₂ : 4 * m - (m - (k + 1)) = 3 * m + k + 1 := by omega
    have hbin := Nat.choose_succ_right_eq (4 * m) (m - (k + 1))
    rw [h₁, h₂] at hbin
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hbin
    push_cast [Nat.cast_sub hk] at hcast
    have hs : k + 1 ≤ m := h
    simp only [weight, ite_eq_left hk, ite_eq_left hs, pow_succ]
    linear_combination -3 * (3 : ℝ) ^ k * hcast

/-- The first-moment weight is bounded by one step of a telescoping difference. -/
theorem weight_le_difference (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    ((k : ℝ) / m) * weight m k ≤ weight m k - weight m (k + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hden : 0 < 3 * (m : ℝ) + k + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hm']
  apply (mul_le_mul_iff_right₀ hden).mp
  have hnonneg := mul_nonneg (mul_nonneg
    (show 0 ≤ (k : ℝ) + 1 by positivity) (sub_nonneg.mpr hk')) (weight_nonneg m k)
  have hstep := weight_step m k hk
  nlinarith only [hnonneg, congrArg (fun x => (m : ℝ) * x) hstep]

theorem sum_weight_bound (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ range (m + 1), ((k : ℝ) / m) * weight m k ≤ ((4 * m).choose m : ℕ) := by
  calc
    _ ≤ ∑ k ∈ range (m + 1), (weight m k - weight m (k + 1)) :=
      sum_le_sum fun k hk => weight_le_difference m k hm (by simpa using hk)
    _ = _ := by rw [sum_range_sub']; simp

theorem antitone_weight (m : ℕ) (hm : 0 < m) : Antitone (weight m) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hk : k ≤ m
  · have hn : 0 ≤ ((k : ℝ) / m) * weight m k :=
      mul_nonneg (by positivity) (weight_nonneg m k)
    linarith [weight_le_difference m k hm hk]
  · have hs : ¬ k + 1 ≤ m := by omega
    simp [weight, hk, hs]

/-- Splitting the first moment at `K` leaves at most an `ε` tail and a fixed
head divided by `m`, after division by the central binomial. -/
theorem weighted_abs_le (a : ℕ → ℝ) (m K : ℕ) (ε : ℝ)
    (hm : 0 < m) (hε : 0 ≤ ε) (hsmall : ∀ k, K ≤ k → |a k| ≤ ε) :
    ∑ k ∈ range (m + 1), ((k : ℝ) / m) * weight m k * |a k| ≤
      ((∑ k ∈ range K, (k : ℝ) * |a k|) / m + ε) * weight m 0 := by
  let head (k : ℕ) := ((k : ℝ) / m) * weight m 0 * |a k|
  let moment (k : ℕ) := ((k : ℝ) / m) * weight m k
  have hhead (k : ℕ) : 0 ≤ head k := by
    exact mul_nonneg (mul_nonneg (by positivity) (weight_nonneg m 0)) (abs_nonneg _)
  have hmoment (k : ℕ) : 0 ≤ moment k :=
    mul_nonneg (by positivity) (weight_nonneg m k)
  have hw k : weight m k ≤ weight m 0 := antitone_weight m hm (Nat.zero_le k)
  calc
    _ ≤ ∑ k ∈ range (m + 1), ((if k < K then head k else 0) + ε * moment k) := by
      apply sum_le_sum
      intro k _
      by_cases hk : k < K
      · rw [ite_eq_left hk]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg hε (hmoment k))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw k) (by positivity))
          (abs_nonneg _)
      · rw [ite_eq_right hk, zero_add, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hsmall k (Nat.le_of_not_gt hk)) (hmoment k)
    _ = (∑ k ∈ (range (m + 1)).filter (· < K), head k) +
      ε * ∑ k ∈ range (m + 1), moment k := by
        rw [sum_add_distrib, ← sum_filter, mul_sum]
    _ ≤ (∑ k ∈ range K, head k) + ε * weight m 0 := by
      apply add_le_add
      · apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact mem_range.mpr (mem_filter.mp hk).2
        · intro k _ _
          exact hhead k
      · exact mul_le_mul_of_nonneg_left (by simpa [moment] using sum_weight_bound m hm) hε
    _ = _ := by
      rw [add_mul, sum_div, sum_mul]
      congr 1
      apply sum_congr rfl
      intro k _
      unfold head
      ring

/-- The normalized Lagrange sum tends to zero whenever its rescaled input
coefficients do. The weights have bounded mass and each fixed position vanishes. -/
theorem lagrangeSum_tendsto_zero (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun m =>
      (∑ k ∈ range (m + 1), ((k : ℝ) / m) * weight m k * a k) / weight m 0)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at ha ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ha (ε / 2) (by positivity))
  let head := ∑ k ∈ range K, (k : ℝ) * |a k|
  have hhead : Tendsto (fun m : ℕ => head / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul head
  rw [Metric.tendsto_nhds] at hhead
  filter_upwards [hhead (ε / 2) (by positivity), eventually_gt_atTop (0 : ℕ)] with m hsm hm
  have hn : 0 ≤ head / (m : ℝ) :=
    div_nonneg (sum_nonneg fun k _ => by positivity) (by positivity)
  have hlt : head / (m : ℝ) < ε / 2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hn] at hsm
  have hw : 0 < weight m 0 := by
    rw [weight_zero]
    exact_mod_cast Nat.choose_pos (show m ≤ 4 * m by omega)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  calc
    |∑ k ∈ range (m + 1), ((k : ℝ) / m) * weight m k * a k| ≤
        ∑ k ∈ range (m + 1), ((k : ℝ) / m) * weight m k * |a k| := by
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      refine sum_congr rfl fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (weight_nonneg m k))]
    _ ≤ (head / m + ε / 2) * weight m 0 :=
      weighted_abs_le a m K (ε / 2) hm (by positivity)
        (fun k hk => le_of_lt (by simpa [Real.dist_eq] using hK k hk))
    _ < ε * weight m 0 := by gcongr; linarith

/-- The coefficient of the counting series, as evaluated in the manuscript. -/
def countCoefficient (m : ℕ) : ℝ :=
  2 * ((4 * m + 1).choose (m + 1) : ℕ) / ((3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2))

theorem countCoefficient_pos (m : ℕ) : 0 < countCoefficient m := by
  unfold countCoefficient
  have hp : 0 < (4 * m + 1).choose (m + 1) :=
    Nat.choose_pos (by omega)
  positivity

/-- An elementary comparison, sufficient to pass from the central binomial
denominator to the actual counting coefficient on the scale (m^2). -/
theorem weight_zero_le_countCoefficient (m : ℕ) (hm : 0 < m) :
    weight m 0 ≤ (10 * (m : ℝ)^2) * countCoefficient m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hchoose : weight m 0 ≤ ((4 * m + 1).choose (m + 1) : ℕ) := by
    rw [weight_zero, ← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one, Nat.choose_succ_succ]
    exact_mod_cast Nat.le_add_right ((4 * m).choose m) ((4 * m).choose (m + 1))
  have hc₂ : 0 < countCoefficient m := countCoefficient_pos m
  have hden : 0 < (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) := by positivity
  have heq := (div_mul_cancel₀ (2 * (((4 * m + 1).choose (m + 1) : ℕ) : ℝ)) hden.ne')
  change countCoefficient m * ((3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2)) = _ at heq
  have hbound : (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) ≤ 20 * (m : ℝ) ^ 2 := by
    nlinarith only [hm', sq_nonneg ((m : ℝ) - 1)]
  have hmul := mul_le_mul_of_nonneg_left hbound hc₂.le
  nlinarith only [hchoose, heq, hmul]

/-- Subquadratic growth of the mean from the explicit finite Lagrange sum
and the vanishing sequence of rescaled input coefficients. -/
theorem mean_subquadratic_of_lagrange (a S : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (hS : ∀ m, 0 < m →
      S m = ∑ k ∈ range (m + 1), ((k : ℝ) / m) * weight m k * a k) :
    Tendsto (fun m => S m / (countCoefficient m * (m : ℝ)^2)) atTop (𝓝 0) := by
  have hlim := lagrangeSum_tendsto_zero a ha
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (ε / 10) (by positivity), eventually_gt_atTop (0 : ℕ)] with m hlt hm
  rw [Real.dist_eq, sub_zero] at hlt ⊢
  rw [← hS m hm] at hlt
  have hw : 0 < weight m 0 := by
    rw [weight_zero]
    exact_mod_cast Nat.choose_pos (show m ≤ 4 * m by omega)
  have hden : 0 < countCoefficient m * (m : ℝ)^2 :=
    mul_pos (countCoefficient_pos m) (pow_pos (by exact_mod_cast hm) _)
  rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw] at hlt
  rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  calc
    |S m| < (ε / 10) * weight m 0 := hlt
    _ ≤ ε * (countCoefficient m * (m : ℝ)^2) := by
      have hb := mul_le_mul_of_nonneg_left (weight_zero_le_countCoefficient m hm)
        (show 0 ≤ ε / 10 by positivity)
      convert hb using 1; ring

/-- The coefficients of `(1-z)^(-1/2)`. -/
def central (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / (4 : ℝ)^n

theorem central_nonneg (n : ℕ) : 0 ≤ central n := by unfold central; positivity

theorem central_le_one (n : ℕ) : central n ≤ 1 := by
  unfold central
  exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.centralBinom_le_four_pow n)

theorem central_succ (n : ℕ) :
    central (n + 1) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) * central n := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold central
  rw [pow_succ]
  have hden : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]
  linear_combination 2 * h

/-- A square bound from the central binomial recurrence. -/
theorem central_sq_bound (n : ℕ) : central n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => norm_num [central]
  | succ n ih =>
    have hr : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * ((n : ℝ) + 2) ≤
        (n : ℝ) + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [show (0 : ℝ) ≤ n by positivity]
    rw [central_succ]
    push_cast
    calc
      _ = central n ^ 2 * (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 *
          ((n : ℝ) + 2)) := by ring
      _ ≤ central n ^ 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ ≤ 1 := ih

theorem central_tendsto_zero : Tendsto central atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  refine squeeze_zero central_nonneg (fun n => ?_)
    (show Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hinv)
  have hc : central n ^ 2 ≤ 1 / ((n : ℝ) + 1) :=
    (le_div_iff₀ (by positivity)).2 (central_sq_bound n)
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (central_nonneg n)] using Real.sqrt_le_sqrt hc

/-- Adjacent generalized binomial coefficients, with the denominator cleared. -/
theorem choose_succ_mul (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose r (n + 1) = (r - (n : ℝ)) * Ring.choose r n := by
  have h := Ring.choose_smul_choose r (k := n) (n := n + 1) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm (Ring.choose r n)] at h
  exact h

/-- The coefficients of `(1+z/3)^(7/2)`. -/
def binomialFactor (n : ℕ) : ℝ := Ring.choose (7 / 2 : ℝ) n / (3 : ℝ)^n

theorem binomialFactor_succ (n : ℕ) :
    binomialFactor (n + 1) = ((7 / 2 - (n : ℝ)) / (3 * ((n : ℝ) + 1))) *
      binomialFactor n := by
  unfold binomialFactor
  rw [pow_succ]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : Ring.choose (7 / 2 : ℝ) (n + 1) =
      (7 / 2 - (n : ℝ)) * Ring.choose (7 / 2 : ℝ) n / ((n : ℝ) + 1) :=
    (eq_div_iff hden).2 (by simpa only [mul_comm] using choose_succ_mul (7 / 2 : ℝ) n)
  rw [hc]
  field_simp [hden]

theorem binomialFactor_abs_bound (n : ℕ) :
    |binomialFactor n| ≤ (7 / 3 : ℝ) * (1 / 2 : ℝ)^n := by
  induction n with
  | zero => norm_num [binomialFactor, Ring.choose_zero_right]
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [binomialFactor, Ring.choose_one_right]
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have hden : 0 < 3 * ((n : ℝ) + 1) := by positivity
      have hf : |(7 / 2 - (n : ℝ)) / (3 * ((n : ℝ) + 1))| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
        constructor <;> linarith
      rw [binomialFactor_succ, abs_mul, pow_succ]
      calc
        _ ≤ (1 / 2) * ((7 / 3 : ℝ) * (1 / 2 : ℝ)^n) :=
          mul_le_mul hf ih (abs_nonneg _) (by positivity)
        _ = _ := by ring

theorem binomialFactor_convolution_tendsto_zero :
    Tendsto (fun n => ∑ k ∈ range (n + 1), binomialFactor k * central (n - k))
      atTop (𝓝 0) := by
  let f (n k : ℕ) : ℝ := if k ≤ n then binomialFactor k * central (n - k) else 0
  have hsum : Summable (fun k : ℕ => (7 / 3 : ℝ) * (1 / 2 : ℝ)^k) :=
    (summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).mul_left _
  have hterm (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => binomialFactor k * central (n - k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (central_tendsto_zero.comp (tendsto_sub_atTop_nat k)).const_mul (binomialFactor k)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [f, hn]
  have hbound : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ (7 / 3 : ℝ) * (1 / 2 : ℝ)^k :=
    Eventually.of_forall fun n k => by
      by_cases hk : k ≤ n
      · dsimp [f]
        rw [ite_eq_left hk, abs_mul, abs_of_nonneg (central_nonneg _)]
        calc
          _ ≤ |binomialFactor k| * 1 :=
            mul_le_mul_of_nonneg_left (central_le_one _) (abs_nonneg _)
          _ ≤ _ := by simpa using binomialFactor_abs_bound k
      · simp [f, hk]
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) hsum hterm hbound
  have hsum_eq (n : ℕ) :
      (∑' k, f n k) = ∑ k ∈ range (n + 1), binomialFactor k * central (n - k) := by
    rw [tsum_eq_sum (s := range (n + 1))]
    · exact sum_congr rfl fun k hk => by simp [f, (mem_range_succ_iff.mp hk)]
    · intro k hk
      have hk' : ¬ k ≤ n := fun h => hk (mem_range_succ_iff.mpr h)
      simp [f, hk']
  simpa only [hsum_eq, tsum_zero] using ht

/-- Explicit normalized coefficients of the first-moment input
`Φ(z/3) = ((1+z/3)^(7/2)(1-z)^(-1/2) - (1+z/3)^3)/2`. -/
def rescaledCoefficient (n : ℕ) : ℝ :=
  ((∑ k ∈ range (n + 1), binomialFactor k * central (n - k)) -
    (Nat.choose 3 n : ℝ) / (3 : ℝ)^n) / 2

theorem rescaledCoefficient_tendsto_zero : Tendsto rescaledCoefficient atTop (𝓝 0) := by
  have hpoly : Tendsto (fun n : ℕ => (Nat.choose 3 n : ℝ) / (3 : ℝ)^n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (3 : ℕ)] with n hn
    simp [Nat.choose_eq_zero_of_lt hn]
  change Tendsto (fun n =>
    ((∑ k ∈ range (n + 1), binomialFactor k * central (n - k)) -
      (Nat.choose 3 n : ℝ) / (3 : ℝ)^n) / 2) atTop (𝓝 0)
  simpa [div_eq_mul_inv] using
    (binomialFactor_convolution_tendsto_zero.sub hpoly).mul_const (2 : ℝ)⁻¹

/-- Given the explicit Lagrange coefficient identity for the first moment,
its quotient by the counting coefficient and (m^2) tends to zero. -/
theorem mean_subquadratic (S : ℕ → ℝ)
    (hS : ∀ m, 0 < m →
      S m = ∑ k ∈ range (m + 1), ((k : ℝ) / m) *
        ((4 * m).choose (m - k) : ℕ) * ((3 : ℝ)^k * rescaledCoefficient k)) :
    Tendsto (fun m => S m / (countCoefficient m * (m : ℝ)^2)) atTop (𝓝 0) := by
  apply mean_subquadratic_of_lagrange rescaledCoefficient S rescaledCoefficient_tendsto_zero
  intro m hm
  rw [hS m hm]
  refine sum_congr rfl fun k hk => ?_
  rw [weight, ite_eq_left (mem_range_succ_iff.mp hk)]
  ring

theorem central_eq_negHalfChoose (n : ℕ) :
    central n = (-1 : ℝ)^n * Ring.choose (-1 / 2 : ℝ) n := by
  induction n with
  | zero => norm_num [central, Ring.choose_zero_right]
  | succ n ih =>
    rw [central_succ, ih, pow_succ]
    have hd : (n : ℝ) + 1 ≠ 0 := by positivity
    have hc : Ring.choose (-1 / 2 : ℝ) (n + 1) =
        (-1 / 2 - (n : ℝ)) * Ring.choose (-1 / 2 : ℝ) n / ((n : ℝ) + 1) :=
      (eq_div_iff hd).2 (by simpa only [mul_comm] using choose_succ_mul (-1 / 2 : ℝ) n)
    rw [hc]
    have hd' : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hd, hd']
    ring

/-- The series `Φ(Z/3)` with its binomial powers defined formally. -/
def rescaledInput : PowerSeries ℝ :=
  PowerSeries.C (1 / 2) *
    (PowerSeries.rescale (1 / 3) (PowerSeries.binomialSeries ℝ (7 / 2 : ℝ)) *
      PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℝ (-1 / 2 : ℝ)) -
      PowerSeries.rescale (1 / 3) (PowerSeries.binomialSeries ℝ (3 : ℝ)))

/-- The unscaled input `Φ(Z)` of the Lagrange coefficient formula. -/
def momentInput : PowerSeries ℝ := PowerSeries.rescale 3 rescaledInput

theorem coeff_rescaledInput (n : ℕ) :
    PowerSeries.coeff n rescaledInput = rescaledCoefficient n := by
  have h₃ (k : ℕ) : Ring.choose (3 : ℝ) k = (Nat.choose 3 k : ℝ) := by
    exact Ring.choose_natCast (R := ℝ) 3 k
  unfold rescaledInput rescaledCoefficient
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one, h₃, one_div, inv_pow, Nat.succ_eq_add_one]
  have hs :
      (∑ k ∈ range (n + 1), ((3 : ℝ)^k)⁻¹ * Ring.choose (7 / 2 : ℝ) k *
        ((-1 : ℝ)^(n - k) * Ring.choose (-1 / 2 : ℝ) (n - k))) =
      ∑ k ∈ range (n + 1), binomialFactor k * central (n - k) := by
    refine sum_congr rfl fun k _ => ?_
    rw [binomialFactor, central_eq_negHalfChoose, div_eq_mul_inv]
    ring
  rw [hs]
  ring

theorem coeff_momentInput (n : ℕ) :
    PowerSeries.coeff n momentInput = (3 : ℝ)^n * rescaledCoefficient n := by
  rw [momentInput, PowerSeries.coeff_rescale, coeff_rescaledInput]

/-- Expand the derivative coefficient appearing on the right of Lagrange
inversion. The theorem assumes no composition or inverse-series identity. -/
theorem lagrange_derivative_coefficient (S : PowerSeries ℝ) (m : ℕ) (hm : 0 < m) :
    (1 / (m : ℝ)) * PowerSeries.coeff (m - 1)
      (PowerSeries.derivative S * (1 + PowerSeries.X) ^ (4 * m)) =
      ∑ k ∈ range (m + 1), ((k : ℝ) / m) *
        ((4 * m).choose (m - k) : ℕ) * PowerSeries.coeff k S := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hbin (k : ℕ) :
      PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℝ) ^ (4 * (n + 1))) =
        ((4 * (n + 1)).choose k : ℕ) := by
    rw [← PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) (4 * (n + 1))]
    rw [PowerSeries.binomialSeries_coeff, Ring.choose_natCast, smul_eq_mul, mul_one]
  rw [PowerSeries.coeff_mul, Nat.add_sub_cancel, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum, sum_range_succ' _ (n + 1)]
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_derivative, hbin, Nat.add_sub_add_right]
  push_cast
  ring

/-- Subquadratic first moment for the displayed generating series, conditional
only on the classical Lagrange inversion identity for its derivative coefficient. -/
theorem mean_subquadratic_of_derivative_identity (S : PowerSeries ℝ)
    (hS : ∀ m, 0 < m →
      PowerSeries.coeff m S = (1 / (m : ℝ)) * PowerSeries.coeff (m - 1)
        (PowerSeries.derivative momentInput * (1 + PowerSeries.X) ^ (4 * m))) :
    Tendsto (fun m => PowerSeries.coeff m S / (countCoefficient m * (m : ℝ)^2))
      atTop (𝓝 0) := by
  apply mean_subquadratic
  intro m hm
  rw [hS m hm, lagrange_derivative_coefficient momentInput m hm]
  simp only [coeff_momentInput]

/-- Little-oh form of the normalized convergence, with the same explicit
coefficient identity as the only remaining series hypothesis. -/
theorem firstMoment_isLittleO (S : PowerSeries ℝ)
    (hS : ∀ m, 0 < m →
      PowerSeries.coeff m S = (1 / (m : ℝ)) * PowerSeries.coeff (m - 1)
        (PowerSeries.derivative momentInput * (1 + PowerSeries.X) ^ (4 * m))) :
    Asymptotics.IsLittleO atTop
      (fun m => PowerSeries.coeff m S / countCoefficient m) (fun m => (m : ℝ)^2) := by
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hn : (m : ℝ)^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (by exact_mod_cast hm))
    intro h
    exact (hn h).elim
  · simpa only [div_div] using mean_subquadratic_of_derivative_identity S hS

end Unique231.CoefficientBound
