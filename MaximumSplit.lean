module

public import Mathlib.Data.List.Basic

@[expose] public section

namespace Unique231

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + inversions xs

/-- The only inversions across the maximum split of a 231-avoider
are the pairs consisting of the maximum and a point on its right. -/
theorem inversions_split (L R : List Nat) (M : Nat)
    (left_lt : ∀ x ∈ L, x < M) (right_lt : ∀ x ∈ R, x < M)
    (separated : ∀ x ∈ L, ∀ y ∈ R, x < y) :
    inversions (L ++ M :: R) = inversions L + inversions R + R.length := by
  induction L with
  | nil =>
    have hc : R.countP (fun y => decide (y < M)) = R.length :=
      List.countP_eq_length.mpr (by simpa using right_lt)
    simp [inversions, hc, Nat.add_comm]
  | cons x xs ih =>
    have hx : x < M := left_lt _ (by simp)
    have hc : R.countP (fun y => decide (y < x)) = 0 :=
      List.countP_eq_zero.mpr (by
        intro y hy
        have h : x < y := separated x (by simp) y hy
        simpa using (Nat.le_of_lt h))
    have hrec := ih (fun y hy => left_lt y (by simp [hy]))
      (fun y hy => separated y (by simp [hy]))
    simp [inversions, Nat.not_lt_of_ge (Nat.le_of_lt hx), hc, hrec,
      Nat.add_assoc]

def nonInversions : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (x < y)) + nonInversions xs

/-- After Defant's slide the left block is above the right block.
The increasing pairs crossing the split go from the left block to the maximum. -/
theorem nonInversions_split (L R : List Nat) (M : Nat)
    (left_lt : ∀ x ∈ L, x < M) (right_lt : ∀ x ∈ R, x < M)
    (separated : ∀ x ∈ L, ∀ y ∈ R, y < x) :
    nonInversions (L ++ M :: R) = nonInversions L + nonInversions R + L.length := by
  induction L with
  | nil =>
    have hc : R.countP (fun y => decide (M < y)) = 0 :=
      List.countP_eq_zero.mpr (by
        intro y hy
        simpa using Nat.le_of_lt (right_lt y hy))
    simp [nonInversions, hc]
  | cons x xs ih =>
    have hx : x < M := left_lt _ (by simp)
    have hc : R.countP (fun y => decide (x < y)) = 0 :=
      List.countP_eq_zero.mpr (by
        intro y hy
        simpa using Nat.le_of_lt (separated x (by simp) y hy))
    have hrec := ih (fun y hy => left_lt y (by simp [hy]))
      (fun y hy => separated y (by simp [hy]))
    simp [nonInversions, hx, hc, hrec]
    omega

inductive Action where
  | leaf (value : Nat)
  | join (value : Nat)

def Action.value : Action → Nat
  | .leaf x | .join x => x

/-- The stack stores roots of decreasing full trees, top first. -/
def step : Action → List Nat → Option (List Nat)
  | .leaf x, s => some (x :: s)
  | .join x, a :: b :: rest =>
      if a < x ∧ b < x then some (x :: rest) else none
  | .join _, _ => none

def run : List Action → List Nat → Option (List Nat)
  | [], s => some s
  | a :: as, s => (step a s).bind (run as)

/-- A label larger than every input prevents a run from reaching the
older stack below it, even if the isolated run fails. -/
theorem run_barrier (as : List Action) (M : Nat) (tail s : List Nat)
    (small : ∀ a ∈ as, a.value < M) :
    run as (s ++ M :: tail) = (run as s).map (· ++ M :: tail) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    have ha : a.value < M := small _ (by simp)
    have hs : ∀ b ∈ as, b.value < M := fun b hb => small b (by simp [hb])
    cases a with
    | leaf x => exact ih (x :: s) hs
    | join x =>
      have hn : ¬ M < x := Nat.not_lt_of_ge (show x ≤ M from Nat.le_of_lt ha)
      cases s with
      | nil => cases tail <;> simp [run, step, hn]
      | cons c cs =>
        cases cs with
        | nil => simp [run, step, hn]
        | cons d ds =>
          by_cases h : c < x ∧ d < x
          · simpa [run, step, h] using ih (x :: ds) hs
          · simp [run, step, h]

end Unique231
