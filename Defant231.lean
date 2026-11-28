module

public import MaximumSplit
public import EmpiricalPermuton
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Permutation
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Uniquely sorted 231-avoiders and their finite inversion moments

The West stack-sorting map acts on actual permutation words. For every
positive size the deterministic reading accepts exactly the words with one
physical preimage. At a maximum in a 231-avoider the remaining labels give
two independent standardized 231-avoiders. This yields a size recurrence
for the joint law of terminal stack height and inversion number.

`Defant.physical_moments_recursive` identifies the numerator and denominator
of the actual mean with two explicit recursive sums. The series built from
these physical counts and moments satisfy the catalytic and polynomial kernel
identities before substitution of a critical branch. The limiting
subquadratic estimate for their ratio is a hypothesis in the final theorem.
-/

@[expose] public section

namespace Unique231

/-- The first letter and every letter following a descent are leaves;
every other letter is a join. The first argument is the previous letter. -/
def letterAction : Option Nat → Nat → Action
  | none, x => .leaf x
  | some p, x => if x < p then .leaf x else .join x

def actionsAfter : Option Nat → List Nat → List Action
  | _, [] => []
  | p, x :: xs => letterAction p x :: actionsAfter (some x) xs

def wordActions (w : List Nat) : List Action := actionsAfter none w

/-- Final stack of roots (top first) of the reading, `none` on failure. -/
def readWord (w : List Nat) : Option (List Nat) := run (wordActions w) []

/-- Final stack size: the exponent of `u` in `F(z,u)`. -/
def stackHeight (w : List Nat) : Option Nat := (readWord w).map List.length

/-- Join at `M` on the final stack of a nonempty `L`, then the stack `r`
of `R` placed above `M`. -/
def joinMax (M : Nat) (r : Option (List Nat)) : List Nat → Option (List Nat)
  | [] => none
  | [_] => none
  | _ :: _ :: rest => r.map (· ++ M :: rest)

example : stackHeight [2, 1, 3] = some 1 := by decide
example : stackHeight [1, 3, 2] = none := by decide

/-! ### Actions of a word -/

theorem letterAction_value (p : Option Nat) (x : Nat) :
    (letterAction p x).value = x := by
  cases p with
  | none => rfl
  | some q =>
    by_cases h : x < q
    · simp [letterAction, h, Action.value]
    · simp [letterAction, h, Action.value]

theorem actionsAfter_map_value (p : Option Nat) (w : List Nat) :
    (actionsAfter p w).map Action.value = w := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih =>
    show (letterAction p x).value :: (actionsAfter (some x) xs).map Action.value = x :: xs
    rw [letterAction_value, ih]

theorem value_lt_of_mem_actionsAfter {p : Option Nat} {w : List Nat} {M : Nat}
    (hw : ∀ x ∈ w, x < M) : ∀ a ∈ actionsAfter p w, a.value < M := by
  intro a ha
  have h : a.value ∈ (actionsAfter p w).map Action.value :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [actionsAfter_map_value] at h
  exact hw _ h

/-- After the maximum, the first letter of `R` is a leaf, as in the
isolated reading of `R`. -/
theorem actionsAfter_some_of_lt (M : Nat) (R : List Nat) (hR : ∀ y ∈ R, y < M) :
    actionsAfter (some M) R = wordActions R := by
  cases R with
  | nil => rfl
  | cons r rs =>
    have h : r < M := hR r (by simp)
    show letterAction (some M) r :: actionsAfter (some r) rs =
      letterAction none r :: actionsAfter (some r) rs
    simp [letterAction, h]

/-- After a nonempty block below `M`, the letter `M` is a join. -/
theorem actionsAfter_cons_append_max (p : Option Nat) (x : Nat) (xs R : List Nat)
    (M : Nat) (h : ∀ y ∈ x :: xs, y < M) :
    actionsAfter p (x :: xs ++ M :: R) =
      actionsAfter p (x :: xs) ++ Action.join M :: actionsAfter (some M) R := by
  induction xs generalizing p x with
  | nil =>
    have hx : x < M := h x (by simp)
    have hn : ¬ M < x := by omega
    show letterAction p x :: letterAction (some x) M :: actionsAfter (some M) R =
      letterAction p x :: Action.join M :: actionsAfter (some M) R
    simp [letterAction, hn]
  | cons y ys ih =>
    have h' : ∀ z ∈ y :: ys, z < M := fun z hz => h z (List.mem_cons.mpr (Or.inr hz))
    show letterAction p x :: actionsAfter (some x) (y :: ys ++ M :: R) =
      letterAction p x ::
        (actionsAfter (some x) (y :: ys) ++ Action.join M :: actionsAfter (some M) R)
    rw [ih (some x) y h']

theorem wordActions_max_nil (M : Nat) (R : List Nat) (hR : ∀ y ∈ R, y < M) :
    wordActions (M :: R) = Action.leaf M :: wordActions R :=
  congrArg (List.cons (Action.leaf M)) (actionsAfter_some_of_lt M R hR)

theorem wordActions_cons_append_max (M x : Nat) (xs R : List Nat)
    (hL : ∀ y ∈ x :: xs, y < M) (hR : ∀ y ∈ R, y < M) :
    wordActions (x :: xs ++ M :: R) =
      wordActions (x :: xs) ++ Action.join M :: wordActions R := by
  show actionsAfter none (x :: xs ++ M :: R) =
    actionsAfter none (x :: xs) ++ Action.join M :: wordActions R
  rw [actionsAfter_cons_append_max none x xs R M hL, actionsAfter_some_of_lt M R hR]

/-! ### Stack operations -/

theorem run_append (as bs : List Action) (s : List Nat) :
    run (as ++ bs) s = (run as s).bind (run bs) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    show (step a s).bind (run (as ++ bs)) = ((step a s).bind (run as)).bind (run bs)
    cases step a s with
    | none => rfl
    | some t => exact ih t

/-- Roots stay below `M` if the initial stack and all labels are below `M`. -/
theorem run_bound (as : List Action) (M : Nat) :
    ∀ s t : List Nat, (∀ a ∈ as, a.value < M) → (∀ y ∈ s, y < M) →
      run as s = some t → ∀ y ∈ t, y < M := by
  induction as with
  | nil =>
    intro s t _ hs h
    cases Option.some.inj h
    exact hs
  | cons a as ih =>
    intro s t has hs h
    have ha : a.value < M := has a (by simp)
    have has' : ∀ b ∈ as, b.value < M := fun b hb => has b (by simp [hb])
    cases a with
    | leaf x =>
      refine ih (x :: s) t has' ?_ h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact hs y hy
    | join x =>
      cases s with
      | nil => simp [run, step] at h
      | cons c cs =>
        cases cs with
        | nil => simp [run, step] at h
        | cons d rest =>
          by_cases hc : c < x ∧ d < x
          · have h' : run as (x :: rest) = some t := by
              simpa [run, step, hc] using h
            refine ih (x :: rest) t has' ?_ h'
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ha
            · exact hs y (by simp [hy])
          · simp [run, step, hc] at h

/-- The join at `M`, then `R` read independently above the barrier `M`. -/
theorem run_join_max (M : Nat) (R t : List Nat) (hR : ∀ y ∈ R, y < M)
    (ht : ∀ y ∈ t, y < M) :
    run (Action.join M :: wordActions R) t = joinMax M (readWord R) t := by
  cases t with
  | nil => rfl
  | cons a t' =>
    cases t' with
    | nil => rfl
    | cons b rest =>
      have ha : a < M := ht a (by simp)
      have hb : b < M := ht b (by simp)
      have hstep : step (Action.join M) (a :: b :: rest) = some (M :: rest) := by
        simp [step, ha, hb]
      show (step (Action.join M) (a :: b :: rest)).bind (run (wordActions R)) =
        (readWord R).map (· ++ M :: rest)
      rw [hstep]
      exact run_barrier (wordActions R) M rest []
        (value_lt_of_mem_actionsAfter (p := none) hR)

/-! ### Lemma `split`: final stack, height, success -/

theorem readWord_max_nil (M : Nat) (R : List Nat) (hR : ∀ y ∈ R, y < M) :
    readWord (M :: R) = (readWord R).map (· ++ [M]) := by
  show run (wordActions (M :: R)) [] = (run (wordActions R) []).map (· ++ [M])
  rw [wordActions_max_nil M R hR]
  exact run_barrier (wordActions R) M [] [] (value_lt_of_mem_actionsAfter (p := none) hR)

theorem readWord_max_cons (M x : Nat) (xs R : List Nat)
    (hL : ∀ y ∈ x :: xs, y < M) (hR : ∀ y ∈ R, y < M) :
    readWord (x :: xs ++ M :: R) = (readWord (x :: xs)).bind (joinMax M (readWord R)) := by
  show run (wordActions (x :: xs ++ M :: R)) [] =
    (run (wordActions (x :: xs)) []).bind (joinMax M (readWord R))
  rw [wordActions_cons_append_max M x xs R hL hR, run_append]
  cases hrun : run (wordActions (x :: xs)) [] with
  | none => rfl
  | some t =>
    exact run_join_max M R t hR
      (run_bound (wordActions (x :: xs)) M [] t
        (value_lt_of_mem_actionsAfter (p := none) hL) (by simp) hrun)

theorem readWord_split (L R : List Nat) (M : Nat)
    (hL : ∀ y ∈ L, y < M) (hR : ∀ y ∈ R, y < M) :
    readWord (L ++ M :: R) =
      if L = [] then (readWord R).map (· ++ [M])
      else (readWord L).bind (joinMax M (readWord R)) := by
  cases L with
  | nil =>
    rw [ite_eq_left rfl]
    exact readWord_max_nil M R hR
  | cons x xs =>
    have hne : x :: xs ≠ [] := by simp
    rw [ite_eq_right hne]
    exact readWord_max_cons M x xs R hL hR

theorem stackHeight_max_nil (M : Nat) (R : List Nat) (hR : ∀ y ∈ R, y < M) :
    stackHeight (M :: R) = (stackHeight R).map (· + 1) := by
  unfold stackHeight
  rw [readWord_max_nil M R hR]
  cases readWord R with
  | none => rfl
  | some s => simp

theorem stackHeight_max_cons (M x : Nat) (xs R : List Nat)
    (hL : ∀ y ∈ x :: xs, y < M) (hR : ∀ y ∈ R, y < M) :
    stackHeight (x :: xs ++ M :: R) =
      (stackHeight (x :: xs)).bind fun h =>
        if 2 ≤ h then (stackHeight R).map (fun k => h - 1 + k) else none := by
  unfold stackHeight
  rw [readWord_max_cons M x xs R hL hR]
  cases readWord (x :: xs) with
  | none => rfl
  | some s =>
    cases s with
    | nil => simp [joinMax]
    | cons a s' =>
      cases s' with
      | nil => simp [joinMax]
      | cons b rest =>
        have h2 : 2 ≤ (a :: b :: rest).length := by
          simp only [List.length_cons]; omega
        cases readWord R with
        | none =>
          show (none : Option Nat) =
            if 2 ≤ (a :: b :: rest).length then none else none
          rw [ite_eq_left h2]
        | some sR =>
          show some (sR ++ M :: rest).length =
            if 2 ≤ (a :: b :: rest).length then
              some ((a :: b :: rest).length - 1 + sR.length) else none
          rw [ite_eq_left h2]
          simp only [List.length_append, List.length_cons, Option.some.injEq]
          omega

/-- Lemma `split`, height part: `1 + h_R` for empty `L`,
`h_L - 1 + h_R` if `h_L ≥ 2`, failure otherwise. -/
theorem stackHeight_split (L R : List Nat) (M : Nat)
    (hL : ∀ y ∈ L, y < M) (hR : ∀ y ∈ R, y < M) :
    stackHeight (L ++ M :: R) =
      if L = [] then (stackHeight R).map (· + 1)
      else (stackHeight L).bind fun h =>
        if 2 ≤ h then (stackHeight R).map (fun k => h - 1 + k) else none := by
  cases L with
  | nil =>
    rw [ite_eq_left rfl]
    exact stackHeight_max_nil M R hR
  | cons x xs =>
    have hne : x :: xs ≠ [] := by simp
    rw [ite_eq_right hne]
    exact stackHeight_max_cons M x xs R hL hR

/-- Lemma `split`, success part. -/
theorem admissible_split (L R : List Nat) (M : Nat)
    (hL : ∀ y ∈ L, y < M) (hR : ∀ y ∈ R, y < M) :
    (stackHeight (L ++ M :: R)).isSome ↔
      (stackHeight R).isSome ∧ (L = [] ∨ ∃ h, stackHeight L = some h ∧ 2 ≤ h) := by
  rw [stackHeight_split L R M hL hR]
  by_cases h0 : L = []
  · subst h0
    cases stackHeight R <;> simp
  · rw [ite_eq_right h0]
    cases stackHeight L with
    | none => simp [h0]
    | some h =>
      by_cases h2 : 2 ≤ h <;> cases stackHeight R <;> simp [h0, h2]

namespace Defant

local instance (N : Nat) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

/-- West's deterministic stack-sorting map, recursively splitting the actual
input word at its maximum. With repeated maxima we split at the first one. -/
def west (w : List Nat) : List Nat :=
  if h : w = [] then [] else
    let M := w.max h
    let j := w.idxOf M
    west (w.take j) ++ west (w.drop (j+1)) ++ [M]
termination_by w.length
decreasing_by
  all_goals have hj := List.idxOf_lt_length_of_mem (List.max_mem h)
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

@[simp] theorem west_nil : west [] = [] := by rw [west]; simp

/-- The defining equation at any strict maximum, independently of order in L and R. -/
theorem west_split (L R : List Nat) (M : Nat)
    (hL : ∀ y ∈ L, y < M) (hR : ∀ y ∈ R, y < M) :
    west (L ++ M :: R) = west L ++ west R ++ [M] := by
  have hn : L ++ M :: R ≠ [] := by simp
  have hmax : (L ++ M :: R).max hn = M := by
    apply (List.max_eq_iff hn).2
    refine ⟨by simp, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact Nat.le_of_lt (hL _ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact Nat.le_of_lt (hR _ hy)
  have hout : M ∉ L := fun hx => (Nat.lt_irrefl _) (hL _ hx)
  have hj : (L ++ M :: R).idxOf M = L.length := by simp [List.idxOf_append, hout]
  rw [west, dite_eq_right hn, hmax]
  simp [hj]

/-- Sorting preserves the word's multiset, so every preimage in a fiber
uses precisely the physical labels of the target. -/
theorem west_perm (w : List Nat) : (west w).Perm w := by
  by_cases h : w = []
  · simp [h]
  · let M := w.max h
    let j := w.idxOf M
    have hj : j < w.length := List.idxOf_lt_length_of_mem (List.max_mem h)
    have hw : w.take j ++ M :: w.drop (j+1) = w := by
      have hdrop := List.drop_eq_getElem_cons (i := j) hj
      rw [List.getElem_idxOf] at hdrop
      rw [← hdrop, List.take_append_drop]
    have hleft : (west (w.take j)).Perm (w.take j) := west_perm (w.take j)
    have hright : (west (w.drop (j+1))).Perm (w.drop (j+1)) := west_perm (w.drop (j+1))
    rw [west, dite_eq_right h]
    change ((west (w.take j) ++ west (w.drop (j+1))) ++ [M]).Perm w
    apply ((hleft.append hright).append_right [M]).trans
    have hmove : ((w.take j ++ w.drop (j+1)) ++ [M]).Perm
        (w.take j ++ M :: w.drop (j+1)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    simpa only [hw] using hmove
termination_by w.length
decreasing_by
  · simp [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Strong induction at the maximum of a word of distinct labels. -/
theorem max_induct {P : List Nat → Prop} (h0 : P [])
    (hstep : ∀ L R M, (∀ x ∈ L, x < M) → (∀ x ∈ R, x < M) →
      P L → P R → P (L ++ M :: R)) (w : List Nat) (hw : w.Nodup) : P w := by
  revert hw
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    intro hd
    by_cases hn : w = []
    · simpa [hn] using h0
    · let M := w.max hn
      let j := w.idxOf M
      let L := w.take j
      let R := w.drop (j+1)
      have hj : j < w.length := List.idxOf_lt_length_of_mem (List.max_mem hn)
      have hw : L ++ M :: R = w := by
        have hdrop := List.drop_eq_getElem_cons (i := j) hj
        rw [List.getElem_idxOf] at hdrop
        simp only [L,R,← hdrop,List.take_append_drop]
      have hnd : (L ++ M :: R).Nodup := by simpa only [hw] using hd
      obtain ⟨hndl,hndr,hdis⟩ := List.nodup_append.mp hnd
      obtain ⟨hMR,hRnodup⟩ := List.nodup_cons.mp hndr
      have hL : ∀ x ∈ L, x < M := by
        intro x hx
        have hxw : x ∈ w := hw ▸ List.mem_append_left (M :: R) hx
        have hle : x ≤ M := List.le_max_of_mem hxw
        exact lt_of_le_of_ne hle (hdis x hx M (by simp))
      have hR : ∀ x ∈ R, x < M := by
        intro x hx
        have hxw : x ∈ w := hw ▸ List.mem_append_right L (List.mem_cons_of_mem M hx)
        have hle : x ≤ M := List.le_max_of_mem hxw
        exact lt_of_le_of_ne hle (fun h => hMR (h ▸ hx))
      have hsl : L.length < w.length := by simp [L]; omega
      have hsr : R.length < w.length := by simp [R]; omega
      simpa only [hw] using hstep L R M hL hR (ih L hsl hndl) (ih R hsr hRnodup)

private theorem west_last {w : List Nat} (h : w ≠ []) : ∃ v, west w = v ++ [w.max h] := by
  rw [west, dite_eq_right h]
  exact ⟨_,rfl⟩

/-- A witness built by the reading has either zero or two children. -/
inductive FullTree where
  | leaf (x : Nat)
  | node (left right : FullTree) (x : Nat)

def FullTree.root : FullTree → Nat
  | .leaf x | .node _ _ x => x

def FullTree.inorder : FullTree → List Nat
  | .leaf x => [x]
  | .node l r x => l.inorder ++ x :: r.inorder

def FullTree.postorder : FullTree → List Nat
  | .leaf x => [x]
  | .node l r x => l.postorder ++ r.postorder ++ [x]

def FullTree.good : FullTree → Prop
  | .leaf _ => True
  | .node l r x => l.good ∧ r.good ∧ l.root < x ∧ r.root < x

theorem FullTree.bounded (t : FullTree) (ht : t.good) :
    ∀ x ∈ t.inorder, x ≤ t.root := by
  induction t with
  | leaf x => simp [inorder, root]
  | node l r M il ir =>
    obtain ⟨hl,hr, hL,hR⟩ := ht
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.le_trans (il hl x hx) (Nat.le_of_lt hL)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact Nat.le_trans (ir hr x hx) (Nat.le_of_lt hR)

theorem FullTree.west_inorder (t : FullTree) (ht : t.good) : west t.inorder = t.postorder := by
  induction t with
  | leaf x =>
    simpa [inorder, postorder] using west_split [] [] x (by simp) (by simp)
  | node l r M il ir =>
    obtain ⟨hl,hr,hL,hR⟩ := ht
    rw [inorder, postorder, west_split _ _ M
      (fun x hx => Nat.lt_of_le_of_lt (l.bounded hl x hx) hL)
      (fun x hx => Nat.lt_of_le_of_lt (r.bounded hr x hx) hR), il hl, ir hr]

/-- Postorder of a stack of completed trees, with the newest tree first. -/
def forestPost : List FullTree → List Nat
  | [] => []
  | t :: ts => forestPost ts ++ t.postorder

theorem witness_run (as : List Action) (fs : List FullTree) {s : List Nat}
    (hgood : ∀ t ∈ fs, t.good) (h : run as (fs.map FullTree.root) = some s) :
    ∃ gs : List FullTree, gs.map FullTree.root = s ∧ (∀ t ∈ gs, t.good) ∧
      forestPost gs = forestPost fs ++ as.map Action.value := by
  induction as generalizing fs with
  | nil =>
    refine ⟨fs, ?_, hgood, by simp⟩
    simpa [run] using h
  | cons a as ih =>
    cases a with
    | leaf x =>
      let t := FullTree.leaf x
      have hrun : run as ((t :: fs).map FullTree.root) = some s := h
      have hg : ∀ u ∈ t :: fs, u.good := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · trivial
        · exact hgood u hu
      obtain ⟨gs,hr,hg,hp⟩ := ih (t :: fs) hg hrun
      exact ⟨gs,hr,hg,by simpa [t, forestPost, FullTree.postorder, Action.value, List.append_assoc] using hp⟩
    | join x =>
      cases fs with
      | nil => simp [run, step] at h
      | cons a fs =>
        cases fs with
        | nil => simp [run, step] at h
        | cons b rest =>
          by_cases hlt : a.root < x ∧ b.root < x
          · let t := FullTree.node b a x
            have hrun : run as ((t :: rest).map FullTree.root) = some s := by
              change run as (x :: rest.map FullTree.root) = some s
              simpa [run, step, hlt] using h
            have hg : ∀ u ∈ t :: rest, u.good := by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu
              · exact ⟨hgood b (by simp), hgood a (by simp), hlt.2, hlt.1⟩
              · exact hgood u (by simp [hu])
            obtain ⟨gs,hr,hg,hp⟩ := ih (t :: rest) hg hrun
            exact ⟨gs,hr,hg,by simpa [t, forestPost, FullTree.postorder, Action.value,
              List.append_assoc] using hp⟩
          · simp [run, step, hlt] at h

theorem accepted_has_preimage {w : List Nat} (hw : stackHeight w = some 1) :
    ∃ v : List Nat, v.Perm w ∧ west v = w := by
  cases hread : readWord w with
  | none => simp [stackHeight, hread] at hw
  | some s =>
    have hlen : s.length = 1 := by simpa [stackHeight, hread] using hw
    obtain ⟨gs, he, hg, hpost⟩ := witness_run (wordActions w) [] (by simp) hread
    have hglen : gs.length = 1 := by simpa [← he] using hlen
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hglen
    have ht : t.postorder = w := by
      simpa [forestPost, wordActions, actionsAfter_map_value] using hpost
    have hsort := (t.west_inorder (hg t (by simp))).trans ht
    exact ⟨t.inorder, hsort ▸ (west_perm t.inorder).symm, hsort⟩

def isJoin : Action → Bool
  | .leaf _ => false
  | .join _ => true

theorem run_length (as : List Action) (stack : List Nat) {s : List Nat}
    (h : run as stack = some s) :
    s.length + 2 * as.countP isJoin = stack.length + as.length := by
  induction as generalizing stack with
  | nil => simpa [run] using congrArg (Option.map List.length) h.symm
  | cons a as ih =>
    cases a with
    | leaf x =>
      have h' := ih (x :: stack) h
      simp only [List.length_cons] at h'
      simp [isJoin]; omega
    | join x =>
      cases stack with
      | nil => simp [run, step] at h
      | cons a stack =>
        cases stack with
        | nil => simp [run, step] at h
        | cons b rest =>
          by_cases hlt : a < x ∧ b < x
          · have h' := ih (x :: rest) (by simpa [run, step, hlt] using h)
            simp only [List.length_cons] at h'
            simp [List.countP_cons, isJoin]; omega
          · simp [run, step, hlt] at h

/-- An accepted word has the maximal possible number of forced leaves: every
join consumes two children and reduces the stack size by one. -/
theorem accepted_length {w : List Nat} (hw : stackHeight w = some 1) :
    w.length = 2 * (wordActions w).countP isJoin + 1 := by
  cases hr : readWord w with
  | none => simp [stackHeight, hr] at hw
  | some s =>
    have hs : s.length = 1 := by simpa [stackHeight, hr] using hw
    have h := run_length (wordActions w) [] hr
    have hl := congrArg List.length (actionsAfter_map_value none w)
    change ((wordActions w).map Action.value).length = w.length at hl
    simp only [List.length_map] at hl
    simp [hs] at h
    omega

def word {n : Nat} (p : Equiv.Perm (Fin n)) : List Nat :=
  List.ofFn fun i => (p i).val

theorem word_nodup {n : Nat} (p : Equiv.Perm (Fin n)) : (word p).Nodup :=
  List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.injective)

/-- A length-three subword exhibits 231 exactly when the last value is smallest
and the middle value is largest. -/
def is231 : List Nat → Bool
  | [a,b,c] => decide (c < a ∧ a < b)
  | _ => false

def avoids231 (w : List Nat) : Bool := !(w.sublists.any is231)

theorem avoids231_iff (w : List Nat) :
    avoids231 w = true ↔ ∀ a b c : Nat, [a,b,c].Sublist w → ¬(c < a ∧ a < b) := by
  simp only [avoids231, Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro h a b c hs
    simpa [is231] using h [a,b,c] (List.mem_sublists.mpr hs)
  · intro h t ht
    cases t with
    | nil => simp [is231]
    | cons a t =>
      cases t with
      | nil => simp [is231]
      | cons b t =>
        cases t with
        | nil => simp [is231]
        | cons c t =>
          cases t with
          | nil => simpa [is231] using h a b c (List.mem_sublists.mp ht)
          | cons x xs => simp [is231]

theorem separated_of_avoids231 {L R : List Nat} {M : Nat} (havoid : avoids231 (L ++ M :: R))
    (hd : (L ++ M :: R).Nodup) (hL : ∀ y ∈ L, y < M) :
    ∀ x ∈ L, ∀ y ∈ R, x < y := by
  intro x hx y hy
  have hs : [x,M,y].Sublist (L ++ M :: R) :=
    (List.singleton_sublist.mpr hx).append ((List.singleton_sublist.mpr hy).cons_cons M)
  have hn := (avoids231_iff _).mp havoid x M y hs
  have hne : x ≠ y := (List.nodup_append.mp hd).2.2 x hx y (by simp [hy])
  have htop := hL x hx
  omega

private theorem count_ofFn {n : Nat} (w : Fin n → Nat) (q : Nat → Bool) :
    (List.ofFn w).countP q = ∑ i, if q (w i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
    split <;> omega

theorem inversions_ofFn {n : Nat} (f : Fin n → Nat) :
    inversions (List.ofFn f) = ∑ i, ∑ j, if i < j ∧ f j < f i then 1 else 0 := by
  induction n with
  | zero => simp [inversions]
  | succ n ih =>
    rw [List.ofFn_succ, inversions, Fin.sum_univ_succ]
    rw [count_ofFn, ih]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp

/-- List recursion and the physical statistic used by the probability theorem agree. -/
theorem inversions_word {n : Nat} (p : Equiv.Perm (Fin n)) :
    inversions (word p) = Concentration.inversionCount p := by
  rw [word, inversions_ofFn]
  rfl

/-- The marked reading records its surviving tree count and its inversion toll. -/
def markedReading (w : List Nat) : Option (Nat × Nat) :=
  (stackHeight w).map fun h => (h, inversions w)

theorem markedReading_split (L R : List Nat) (M : Nat)
    (hL : ∀ x ∈ L, x < M) (hR : ∀ x ∈ R, x < M)
    (hd : (L ++ M :: R).Nodup) (havoid : avoids231 (L ++ M :: R)) :
    markedReading (L ++ M :: R) =
      (if L = [] then (stackHeight R).map (· + 1) else
        (stackHeight L).bind fun h => if 2 ≤ h then
          (stackHeight R).map (fun k => h-1+k) else none).map
        (fun h => (h, inversions L + inversions R + R.length)) := by
  rw [markedReading, stackHeight_split L R M hL hR,
    inversions_split L R M hL hR (separated_of_avoids231 havoid hd hL)]

/-- The set of actual input permutations which West sends to this output. -/
def fiber {n : Nat} (p : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun q => west (word q) = word p

/-- Physical class of 231-avoiding uniquely sorted permutations of length N. -/
def family (N : Nat) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun p => avoids231 (word p) ∧ (fiber p).card = 1

@[simp] theorem mem_fiber {n : Nat} (p q : Equiv.Perm (Fin n)) :
    q ∈ fiber p ↔ west (word q) = word p := by simp [fiber]

/-- Convert any reordering of an actual diagram word back into a permutation. -/
theorem physical_of_reordering {n : Nat} (p : Equiv.Perm (Fin n)) {v : List Nat}
    (hv : v.Perm (word p)) : ∃ q : Equiv.Perm (Fin n), word q = v := by
  have hlen : v.length = n := by simpa [word] using hv.length_eq
  have hd : v.Nodup := hv.nodup_iff.mpr (word_nodup p)
  have hsmall (x : Nat) (hx : x ∈ v) : x < n := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show x ∈ word p from hv.mem_iff.mp hx)
    exact (p i).isLt
  let g (i : Fin n) : Fin n := ⟨v[i.val]'(by omega), hsmall _ (List.getElem_mem _)⟩
  have hinj : Function.Injective g := by
    intro i j he
    apply Fin.ext
    exact hd.eq_of_getElem_eq (by omega) (by omega) (congrArg Fin.val he)
  let q := Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨q, ?_⟩
  apply List.ext_getElem
  · simp [word, hlen]
  · intro i h₁ h₂
    simp [word,q,g]
    rfl

theorem accepted_has_physical_preimage {n : Nat} (p : Equiv.Perm (Fin n))
    (h : stackHeight (word p) = some 1) : (fiber p).Nonempty := by
  obtain ⟨v,hv,hs⟩ := accepted_has_preimage h
  obtain ⟨q,hq⟩ := physical_of_reordering p hv
  exact ⟨q, (mem_fiber p q).mpr (hq ▸ hs)⟩

def descents : List Nat → Nat
  | [] | [_] => 0
  | x :: y :: xs => (if y < x then 1 else 0) + descents (y :: xs)

private theorem desc_boundary (A : List Nat) (a b : Nat) (B : List Nat) :
    descents ((A ++ [a]) ++ b :: B) =
      descents (A ++ [a]) + descents (b :: B) + (if b < a then 1 else 0) := by
  induction A with
  | nil => simp [descents]; omega
  | cons x xs ih =>
    cases xs with
    | nil => simp [descents]; omega
    | cons y ys =>
      change (if y < x then 1 else 0) + descents (((y::ys) ++ [a]) ++ b::B) =
        ((if y < x then 1 else 0) + descents ((y::ys) ++ [a])) + _ + _
      rw [ih]
      omega

private theorem desc_append_top (A : List Nat) (M : Nat) (h : ∀ x ∈ A, x < M) :
    descents (A ++ [M]) = descents A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hh : ¬M < x := Nat.not_lt_of_ge (Nat.le_of_lt (h x (by simp)))
      simp [descents, hh]
    | cons y ys =>
      change (if y<x then 1 else 0) + descents ((y::ys)++[M]) =
        (if y<x then 1 else 0) + descents (y::ys)
      rw [ih (fun z hz => h z (by simp [hz]))]

private theorem west_small {w : List Nat} {M : Nat} (h : ∀ x ∈ w, x < M) :
    ∀ x ∈ west w, x < M := fun x hx => h x ((west_perm w).mem_iff.mp hx)

theorem sorted_descent_bound (w : List Nat) (hd : w.Nodup) (h : w ≠ []) :
    2 * descents (west w) + 1 ≤ w.length := by
  revert h
  apply max_induct (P := fun w => w ≠ [] → 2*descents (west w)+1 ≤ w.length) _ _ w hd
  · simp
  · intro L R M hL hR il ir _
    have hc : ∀ x ∈ west L ++ west R, x < M := by
      intro x hx
      exact (List.mem_append.mp hx).elim (west_small hL x) (west_small hR x)
    rw [west_split L R M hL hR, desc_append_top _ _ hc]
    by_cases heL : L = []
    · subst L
      by_cases heR : R = []
      · simp [heR, descents]
      · have h1 := ir heR
        simp_all only [west_nil, List.nil_append, List.length_cons]
        omega
    · by_cases heR : R = []
      · subst R
        have h1 := il heL
        simp_all only [west_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
        omega
      · obtain ⟨A,hA⟩ := west_last heL
        have hn : west R ≠ [] := fun e => heR (List.length_eq_zero_iff.mp (by simpa [e] using (west_perm R).length_eq.symm))
        obtain ⟨b,B,hB⟩ := List.exists_cons_of_ne_nil hn
        have h1 := il heL
        have h2 := ir heR
        rw [hA,hB,desc_boundary]
        rw [hA] at h1
        rw [hB] at h2
        simp only [List.length_append, List.length_cons]
        split <;> omega

private theorem actions_append_last (pr : Option Nat) (A : List Nat) (a : Nat) (B : List Nat) :
    actionsAfter pr ((A ++ [a]) ++ B) = actionsAfter pr (A ++ [a]) ++ actionsAfter (some a) B := by
  induction A generalizing pr with
  | nil => rfl
  | cons x xs ih =>
    change letterAction pr x :: actionsAfter (some x) ((xs ++ [a]) ++ B) =
      letterAction pr x :: (actionsAfter (some x) (xs ++ [a]) ++ actionsAfter (some a) B)
    rw [ih]

private theorem actions_boundary {a b : Nat} (A B : List Nat) (h : b < a) :
    wordActions ((A ++ [a]) ++ b :: B) = wordActions (A ++ [a]) ++ wordActions (b :: B) := by
  rw [wordActions, actions_append_last]
  simp [actionsAfter, wordActions, letterAction, h]

private theorem actions_top {A : List Nat} (hA : A ≠ []) (M : Nat) (h : ∀ x ∈ A, x < M) :
    wordActions (A ++ [M]) = wordActions A ++ [.join M] := by
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil hA
  exact wordActions_cons_append_max M a as [] h (by simp)

/-- A richer stack remembers the inorder word of each completed subtree. -/
def decodeStep : Action → List (Nat × List Nat) → Option (List (Nat × List Nat))
  | .leaf x, s => some ((x,[x]) :: s)
  | .join x, (a,A) :: (b,B) :: rest =>
    if a < x ∧ b < x then some ((x,B ++ x :: A) :: rest) else none
  | .join _, _ => none

def decode : List Action → List (Nat × List Nat) → Option (List (Nat × List Nat))
  | [], s => some s
  | a :: as, s => (decodeStep a s).bind (decode as)

private theorem decode_append (as bs : List Action) (fs : List (Nat × List Nat)) :
    decode (as ++ bs) fs = (decode as fs).bind (decode bs) := by
  induction as generalizing fs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, decode]
    cases decodeStep a fs with
    | none => rfl
    | some t => exact ih t

private theorem decode_project (as : List Action) (fs : List (Nat × List Nat)) :
    (decode as fs).map (List.map Prod.fst) = run as (fs.map Prod.fst) := by
  induction as generalizing fs with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | leaf x => exact ih ((x,[x])::fs)
    | join x =>
      rcases fs with _ | ⟨⟨a,A⟩, _ | ⟨⟨b,B⟩,rest⟩⟩
      · rfl
      · rfl
      · by_cases h : a<x ∧ b<x
        · simpa [decode,decodeStep,run,step,h] using ih ((x,B ++ x :: A) :: rest)
        · simp [decode,decodeStep,run,step,h]

/-- On a saturated West output, the deterministic decode reconstructs the input
above any earlier stack. In particular such an output has at most one preimage. -/
theorem decode_saturated (v : List Nat) (hd : v.Nodup) (hv : v ≠ [])
    (hs : 2*descents (west v)+1 = v.length) (fs : List (Nat × List Nat)) :
    decode (wordActions (west v)) fs = some ((v.max hv,v) :: fs) := by
  refine max_induct (P := fun v => v.Nodup → ∀ hv : v ≠ [],
    2*descents (west v)+1 = v.length → ∀ fs,
      decode (wordActions (west v)) fs = some ((v.max hv,v) :: fs)) ?_ ?_ v hd hd hv hs fs
  · simp
  · intro L R M hL hR il ir hNd hn hs fs
    obtain ⟨hnL,hnMR,_⟩ := List.nodup_append.mp hNd
    have hnR := (List.nodup_cons.mp hnMR).2
    have htop : ∀ x ∈ west L ++ west R, x < M := by
      intro x hx
      exact (List.mem_append.mp hx).elim (west_small hL x) (west_small hR x)
    have hmax : (L ++ M :: R).max hn = M := by
      apply (List.max_eq_iff hn).2
      refine ⟨by simp,?_⟩
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Nat.le_of_lt (hL _ hy)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact Nat.le_of_lt (hR _ hy)
    rw [west_split L R M hL hR, desc_append_top _ _ htop] at hs
    rw [hmax, west_split L R M hL hR]
    simp only [List.length_append,List.length_cons] at hs
    by_cases heL : L = []
    · subst L
      by_cases heR : R = []
      · subst R
        simp [wordActions,actionsAfter,letterAction,west_nil,decode,decodeStep]
      · have hb := sorted_descent_bound R hnR heR
        simp only [west_nil,List.nil_append,List.length_nil,Nat.zero_add] at hs
        omega
    · by_cases heR : R = []
      · subst R
        have hb := sorted_descent_bound L hnL heL
        simp only [west_nil,List.append_nil,List.length_nil] at hs
        omega
      · obtain ⟨A,hA⟩ := west_last heL
        obtain ⟨b,B,hB⟩ := List.exists_cons_of_ne_nil
          (show west R ≠ [] from fun e => heR (List.length_eq_zero_iff.mp
            (by simpa [e] using (west_perm R).length_eq.symm)))
        have e := desc_boundary A (L.max heL) b B
        rw [← hA, ← hB] at e
        rw [e] at hs
        have hl := sorted_descent_bound L hnL heL
        have hr := sorted_descent_bound R hnR heR
        have hlt : b < L.max heL := by
          by_contra h
          simp [h] at hs
          omega
        rw [ite_eq_left hlt] at hs
        have sL : 2*descents (west L)+1 = L.length := by omega
        have sR : 2*descents (west R)+1 = R.length := by omega
        have ha := actions_boundary A B hlt
        rw [← hA, ← hB] at ha
        have htt := actions_top (show west L ++ west R ≠ [] by simp [hA]) M htop
        rw [htt, ha, decode_append, decode_append, il hnL heL sL fs]
        simp only [Option.bind_some, ir hnR heR sR]
        have ltop := hL (L.max heL) (List.max_mem heL)
        have rtop := hR (R.max heR) (List.max_mem heR)
        simp [decode, decodeStep, ltop, rtop]

/-- If every label of L is below the first output of R, putting L before
R in the input concatenates the outputs. -/
theorem west_small_prefix (L R : List Nat) (hd : R.Nodup) (b : Nat) (B : List Nat)
    (hb : west R = b :: B) (hsmall : ∀ a ∈ L, a < b) :
    west (L ++ R) = west L ++ west R := by
  refine max_induct (P := fun R => ∀ b B, west R = b :: B →
    (∀ a ∈ L, a < b) → west (L ++ R) = west L ++ west R) ?_ ?_ R hd b B hb hsmall
  · simp
  · intro A C M hA hC iA _ b B hb hL
    have hout := west_split A C M hA hC
    have hbm : b ∈ A ++ M :: C := (west_perm _).mem_iff.mp (by rw [hb]; simp)
    have hbM : b ≤ M := by
      rcases List.mem_append.mp hbm with hh | hh
      · exact Nat.le_of_lt (hA _ hh)
      · rcases List.mem_cons.mp hh with rfl | hh
        · exact le_rfl
        · exact Nat.le_of_lt (hC _ hh)
    have hLA : ∀ x ∈ L ++ A, x < M := fun x hx =>
      (List.mem_append.mp hx).elim (fun h => Nat.lt_of_lt_of_le (hL x h) hbM) (hA x)
    rw [← List.append_assoc, west_split (L ++ A) C M hLA hC, hout]
    by_cases ha : A = []
    · simp [ha]
    · have hna : west A ≠ [] := fun e => ha (List.length_eq_zero_iff.mp
        (by simpa [e] using (west_perm A).length_eq.symm))
      obtain ⟨a,as,hw⟩ := List.exists_cons_of_ne_nil hna
      have he : a = b := by
        rw [hout,hw] at hb
        exact (List.cons.inj hb).1
      rw [iA a as hw (he ▸ hL)]
      simp [List.append_assoc]

/-- Unique input among all reorderings of the same distinct labels. -/
def uniqueInput (v : List Nat) : Prop :=
  ∀ u : List Nat, u.Perm v → west u = west v → u = v

private theorem child_unique (L R : List Nat) (M : Nat)
    (hL : ∀ x ∈ L, x < M) (hR : ∀ x ∈ R, x < M) (hU : uniqueInput (L ++ M :: R)) :
    uniqueInput L ∧ uniqueInput R := by
  constructor
  · intro u hp hs
    have hu := hU (u ++ M :: R) (hp.append_right _) (by
      rw [west_split u R M (fun x hx => hL x (hp.mem_iff.mp hx)) hR, hs,
        west_split L R M hL hR])
    exact List.append_cancel_right hu
  · intro u hp hs
    have hu := hU (L ++ M :: u) ((hp.cons M).append_left L) (by
      rw [west_split L u M hL (fun x hx => hR x (hp.mem_iff.mp hx)), hs,
        west_split L R M hL hR])
    exact (List.cons.inj (List.append_cancel_left hu)).2

private theorem max_front_ne {L R : List Nat} {M : Nat} (hL : ∀ x ∈ L, x < M) (he : L ≠ []) :
    M :: (L ++ R) ≠ L ++ M :: R := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil he
  intro h
  have hx := (List.cons.inj h).1
  exact (Nat.ne_of_lt (hL _ (by simp))) hx.symm

private theorem cannot_merge {L R : List Nat} {M : Nat}
    (hL : ∀ x ∈ L, x < M) (hR : ∀ x ∈ R, x < M) (he : L ≠ [])
    (hu : uniqueInput (L ++ M :: R)) : west (L ++ R) ≠ west L ++ west R := by
  intro hmerge
  have hsmall : ∀ x ∈ L ++ R, x < M := fun x hx => (List.mem_append.mp hx).elim (hL x) (hR x)
  have hperm : (M :: (L ++ R)).Perm (L ++ M :: R) := List.perm_middle.symm
  apply max_front_ne hL he
  apply hu _ hperm
  simpa [hmerge,west_split L R M hL hR] using west_split [] (L ++ R) M (by simp) hsmall

theorem unique_saturates (v : List Nat) (hd : v.Nodup) (hv : v ≠ []) (hu : uniqueInput v) :
    2*descents (west v)+1 = v.length := by
  refine max_induct (P := fun v => v.Nodup → v ≠ [] → uniqueInput v →
    2*descents (west v)+1 = v.length) ?_ ?_ v hd hd hv hu
  · simp
  · intro L R M hL hR iL iR hNd _ hU
    obtain ⟨ndL,ndMR,dis⟩ := List.nodup_append.mp hNd
    have ndR := (List.nodup_cons.mp ndMR).2
    have htop : ∀ x ∈ west L ++ west R, x < M := fun x hx =>
      (List.mem_append.mp hx).elim (west_small hL x) (west_small hR x)
    rw [west_split L R M hL hR, desc_append_top _ _ htop]
    by_cases heL : L = []
    · subst L
      by_cases heR : R = []
      · simp [heR,descents]
      · exfalso
        have hperm : (R ++ [M]).Perm (M :: R) := List.perm_append_comm
        have ha : west (R ++ [M]) = west (M :: R) := by
          have hx := west_split R [] M hR (by simp)
          have hy := west_split [] R M (by simp) hR
          simpa using hx.trans (by simpa using hy.symm)
        have he := hU _ hperm ha
        apply max_front_ne (R := []) hR heR
        simpa using he.symm
    · by_cases heR : R = []
      · subst R
        exact False.elim (cannot_merge hL hR heL hU (by simp))
      · obtain ⟨uL,uR⟩ := child_unique L R M hL hR hU
        have sL := iL ndL heL uL
        have sR := iR ndR heR uR
        obtain ⟨A,hA⟩ := west_last heL
        have hn : west R ≠ [] := fun e => heR (List.length_eq_zero_iff.mp
          (by simpa [e] using (west_perm R).length_eq.symm))
        obtain ⟨b,B,hB⟩ := List.exists_cons_of_ne_nil hn
        have hboundary : b < L.max heL := by
          by_contra! h
          have hbR : b ∈ R := (west_perm R).mem_iff.mp (by rw [hB]; simp)
          have hne := dis (L.max heL) (List.max_mem heL) b (List.mem_cons_of_mem M hbR)
          have hlt : L.max heL < b := lt_of_le_of_ne h hne
          exact cannot_merge hL hR heL hU (west_small_prefix L R ndR b B hB
            (fun x hx => Nat.lt_of_le_of_lt (List.le_max_of_mem hx) hlt))
        have hb := desc_boundary A (L.max heL) b B
        rw [← hA, ← hB, ite_eq_left hboundary] at hb
        rw [hb]
        simp only [List.length_append, List.length_cons]
        omega

private theorem desc_plus_joins (x : Nat) (xs : List Nat) :
    descents (x :: xs) + (actionsAfter (some x) xs).countP isJoin = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hh := ih y
    by_cases h : y < x <;> simp [descents, actionsAfter, letterAction, h, isJoin, List.countP_cons] <;> omega

/-- An accepted word has exactly (length−1)/2 descents. Together with the
physical preimage above this supplies the two conditions in Defant's Theorem 1.1. -/
theorem accepted_saturates_descents {w : List Nat} (h : stackHeight w = some 1) :
    w.length = 2 * descents w + 1 := by
  have hh := accepted_length h
  cases w with
  | nil => simp [stackHeight, readWord, wordActions, actionsAfter, run] at h
  | cons x xs =>
    have hs := desc_plus_joins x xs
    simp [wordActions, actionsAfter, letterAction, isJoin] at hh
    simp only [List.length_cons]
    omega


/-- Membership uses uniqueness among all physical inputs, including those
which themselves contain 231. -/
theorem mem_family {n : Nat} (p : Equiv.Perm (Fin n)) :
    p ∈ family n ↔ avoids231 (word p) = true ∧
      ∃! q : Equiv.Perm (Fin n), west (word q) = word p := by
  rw [family, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [Finset.card_eq_one]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,(mem_fiber p q).mp (by simp [hq]),?_⟩
    intro a ha
    simpa [hq] using (mem_fiber p a).mpr ha
  · rintro ⟨q,hq,huniq⟩
    refine ⟨q,?_⟩
    ext a
    simpa using (show west (word a) = word p ↔ a=q from
      ⟨fun h => huniq a h, fun h => h ▸ hq⟩)

theorem word_injective {n : Nat} : Function.Injective (@word n) := by
  intro p q he
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact congrFun (List.ofFn_injective he) i

/-- The reading criterion is equivalent to a singleton physical West fiber,
uniformly for every positive length, without hypotheses about the pattern. -/
theorem reading_iff_unique {n : Nat} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    stackHeight (word p) = some 1 ↔
      ∃! q : Equiv.Perm (Fin n), west (word q) = word p := by
  have hlen (q : Equiv.Perm (Fin n)) : (word q).length = n := by simp [word]
  have hne (q : Equiv.Perm (Fin n)) : word q ≠ [] := by
    intro e
    have hh := hlen q
    simp [e] at hh
    omega
  constructor
  · intro h
    obtain ⟨q,hq'⟩ := accepted_has_physical_preimage p h
    have hq := (mem_fiber p q).mp hq'
    have hs := accepted_saturates_descents h
    have hdec (r : Equiv.Perm (Fin n)) (hr : west (word r) = word p) :
        decode (wordActions (word p)) [] = some [((word r).max (hne r),word r)] := by
      rw [← hr]
      apply decode_saturated (word r) (word_nodup r) (hne r)
      rw [hr, hlen r]
      exact hs.symm.trans (hlen p)
    refine ⟨q,hq,?_⟩
    intro r hr
    apply word_injective
    have he := (hdec r hr).symm.trans (hdec q hq)
    simpa using congrArg (Option.map (List.map Prod.snd)) he
  · rintro ⟨q,hq,honly⟩
    have hu : uniqueInput (word q) := by
      intro u hu hs
      obtain ⟨r,hr⟩ := physical_of_reordering q hu
      have e := honly r (by change west (word r) = word p; rw [hr,hs,hq])
      simpa [e] using hr.symm
    have hs := unique_saturates (word q) (word_nodup q) (hne q) hu
    have hd := decode_saturated (word q) (word_nodup q) (hne q) hs []
    rw [hq] at hd
    have hp := decode_project (wordActions (word p)) []
    rw [hd] at hp
    have hread : readWord (word p) = some [(word q).max (hne q)] := hp.symm
    simp [stackHeight,hread]

theorem family_eq_reading {n : Nat} (hn : 0 < n) :
    family n = Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      avoids231 (word p) ∧ stackHeight (word p) = some 1) := by
  ext p
  simp only [mem_family, Finset.mem_filter, Finset.mem_univ, true_and,
    reading_iff_unique hn p]

/-- The distinct one-line words obtained by adjoining a maximum to two blocks. -/
def joined (A B : Finset (List Nat)) (M : Nat) : Finset (List Nat) :=
  (A ×ˢ B).image (fun t => t.1 ++ M :: t.2)

theorem sum_joined (A B : Finset (List Nat)) (M ell : Nat)
    (hsize : ∀ L ∈ A, L.length = ell) (f : List Nat → Nat) :
    ∑ w ∈ joined A B M, f w = ∑ L ∈ A, ∑ R ∈ B, f (L ++ M :: R) := by
  unfold joined
  rw [Finset.sum_image]
  · exact Finset.sum_product ..
  · intro x hx y hy h
    have heq : x.1.length = y.1.length :=
      (hsize _ (Finset.mem_product.mp hx).1).trans (hsize _ (Finset.mem_product.mp hy).1).symm
    have hword : x.1 ++ M :: x.2 = y.1 ++ M :: y.2 := h
    exact Prod.ext (List.append_inj_left hword heq)
      (List.cons.inj (List.append_inj_right hword heq)).2

/-- First-moment convolution for a whole pair of blocks. The last term is the
new toll r, once per ordered pair of words. The injectivity in sum_joined
ensures that each resulting word contributes once. -/
theorem joined_inversion_total (A B : Finset (List Nat)) (M ell r : Nat)
    (hsizeL : ∀ L ∈ A, L.length = ell) (hsizeR : ∀ R ∈ B, R.length = r)
    (hL : ∀ L ∈ A, ∀ x ∈ L, x < M) (hR : ∀ R ∈ B, ∀ y ∈ R, y < M)
    (sep : ∀ L ∈ A, ∀ R ∈ B, ∀ x ∈ L, ∀ y ∈ R, x < y) :
    ∑ w ∈ joined A B M, inversions w =
      B.card * (∑ L ∈ A, inversions L) + A.card * (∑ R ∈ B, inversions R) +
      A.card * B.card * r := by
  rw [sum_joined A B M ell hsizeL]
  calc
    _ = ∑ L ∈ A, ∑ R ∈ B, (inversions L + inversions R + r) := by
      apply Finset.sum_congr rfl
      intro L hLA
      apply Finset.sum_congr rfl
      intro R hRB
      rw [inversions_split L R M (hL L hLA) (hR R hRB) (sep L hLA R hRB), hsizeR R hRB]
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_assoc]

/-- Uniform translation of all labels preserves word comparisons and the stack trace. -/
def addAction (k : Nat) : Action → Action
  | .leaf a => .leaf (a+k)
  | .join a => .join (a+k)

private theorem step_add (a : Action) (s : List Nat) (k : Nat) :
    step (addAction k a) (s.map (·+k)) = (step a s).map (List.map (·+k)) := by
  cases a with
  | leaf => rfl
  | join x =>
    cases s with
    | nil => rfl
    | cons u us =>
      cases us with
      | nil => rfl
      | cons v vs =>
        by_cases h : u < x ∧ v < x <;> simp [step, addAction, h]

private theorem run_add (as : List Action) (s : List Nat) (k : Nat) :
    run (as.map (addAction k)) (s.map (·+k)) = (run as s).map (List.map (·+k)) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, run, step_add]
    cases h : step a s with
    | none => rfl
    | some t => exact ih t

private theorem actions_add (pr : Option Nat) (w : List Nat) (k : Nat) :
    actionsAfter (pr.map (·+k)) (w.map (·+k)) = (actionsAfter pr w).map (addAction k) := by
  induction w generalizing pr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, actionsAfter]
    congr 1
    · cases pr with
      | none => rfl
      | some y => by_cases h : x < y <;> simp [letterAction, addAction, h]
    · exact ih (some x)

theorem stackHeight_add (w : List Nat) (k : Nat) : stackHeight (w.map (·+k)) = stackHeight w := by
  have h1 : wordActions (w.map (·+k)) = (wordActions w).map (addAction k) :=
    actions_add none w k
  have h2 := run_add (wordActions w) [] k
  unfold stackHeight readWord
  rw [h1]
  simp only [List.map_nil] at h2
  rw [h2]
  cases run (wordActions w) [] <;> simp

theorem inversions_add (w : List Nat) (k : Nat) : inversions (w.map (·+k)) = inversions w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, inversions, ih, List.countP_map]
    simp [Function.comp_def]

/-- A concrete uniquely sorted avoider at every odd length. -/
def witness : Nat → List Nat
  | 0 => [0]
  | m+1 => ((2*m+1) :: witness m) ++ [2*m+2]

theorem witness_perm (m : Nat) : (witness m).Perm (List.range (2*m+1)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hp := (List.Perm.cons (2*m+1) ih).append_right [2*m+2]
    have hrot : ((2*m+1) :: List.range (2*m+1)).Perm (List.range (2*m+2)) := by
      rw [show 2*m+2 = (2*m+1)+1 by omega, (@List.range_succ (2*m+1))]
      exact List.perm_append_comm (l₁ := [2*m+1])
    exact hp.trans ((hrot.append_right [2*m+2]).trans (by
      rw [show 2*(m+1)+1 = (2*m+2)+1 by omega, (@List.range_succ (2*m+2))]))

private theorem witness_small (m x : Nat) (hx : x ∈ witness m) : x < 2*m+1 :=
  List.mem_range.mp ((witness_perm m).mem_iff.mp hx)

private theorem avoids_top_first (M : Nat) (w : List Nat) (hw : avoids231 w)
    (hsmall : ∀ x ∈ w, x < M) : avoids231 (M :: w) := by
  rw [avoids231_iff] at *
  intro a b c hs hh
  cases hs with
  | cons _ hs => exact hw a b c hs hh
  | cons_cons _ hs =>
    have := hsmall b (hs.subset (by simp))
    omega

private theorem avoids_top_last (M : Nat) (w : List Nat) (hw : avoids231 w)
    (hsmall : ∀ x ∈ w, x < M) : avoids231 (w ++ [M]) := by
  rw [avoids231_iff] at *
  intro a b c hs hh
  have hs' : [c,b,a].Sublist (M :: w.reverse) := by simpa using hs.reverse
  cases hs' with
  | cons _ hs =>
    exact hw a b c (by simpa using hs.reverse) hh
  | cons_cons _ hs =>
    have ha : a ∈ w.reverse := hs.subset (by simp)
    have := hsmall a (by simpa using ha)
    omega

theorem witness_avoids (m : Nat) : avoids231 (witness m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    apply avoids_top_last _ _ (avoids_top_first _ _ ih (witness_small m))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := witness_small m x hx
      omega

theorem witness_height (m : Nat) : stackHeight (witness m) = some 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hL : ∀ x ∈ ((2*m+1) :: witness m), x < 2*m+2 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · have := witness_small m x h
        omega
    change stackHeight (((2*m+1) :: witness m) ++ (2*m+2) :: []) = some 1
    rw [stackHeight_split _ [] _ hL (by simp), stackHeight_max_nil _ _ (witness_small m), ih]
    rfl

theorem family_nonempty (m : Nat) : (family (2*m+1)).Nonempty := by
  have hid (n : Nat) : word (Equiv.refl (Fin n)) = List.range n := by
    apply List.ext_getElem
    · simp [word]
    · intro i h1 h2
      simp [word]
  obtain ⟨p,hp⟩ := physical_of_reordering (v := witness m) (Equiv.refl (Fin (2*m+1)))
    (by rw [hid]; exact witness_perm m)
  refine ⟨p,?_⟩
  rw [family_eq_reading (by omega)]
  simp [hp, witness_avoids, witness_height]

/-- Exact finite first moment for the actual class, using the statistic in the
permuton convergence theorem. -/
def inversionTotal (n : Nat) : Nat := ∑ p ∈ family n, Concentration.inversionCount p

theorem inversionTotal_eq_reading {n : Nat} (hn : 0 < n) :
    inversionTotal n = ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      avoids231 (word p) ∧ stackHeight (word p) = some 1), inversions (word p) := by
  simp only [inversionTotal, family_eq_reading hn, inversions_word]

/-- At the maximum of a physical 231 avoider, the two alphabets are forced:
the left uses the initial interval and the right the translated final interval. -/
theorem forced_alphabets {L R : List Nat} {M : Nat}
    (hp : (L ++ M :: R).Perm (List.range (M+1))) (ha : avoids231 (L ++ M :: R)) :
    L.Perm (List.range L.length) ∧ R.Perm ((List.range R.length).map (·+L.length)) := by
  have hd := hp.nodup_iff.mpr List.nodup_range
  obtain ⟨hdl,hdt,hdis⟩ := List.nodup_append.mp hd
  have hL (x : Nat) (hx : x ∈ L) : x < M := by
    have hh := List.mem_range.mp (hp.mem_iff.mp (List.mem_append_left _ hx))
    have hf := hdis x hx M (List.mem_cons_self ..)
    omega
  have hsep := separated_of_avoids231 ha hd hL
  have hsubset : L.toFinset ⊆ Finset.range L.length := by
    intro x hx'
    have hx := List.mem_toFinset.mp hx'
    have hxM := hL x hx
    have hdown : Finset.range (x+1) ⊆ L.toFinset := by
      intro y hy
      have hy' := Finset.mem_range.mp hy
      have hm := hp.mem_iff.mpr (List.mem_range.mpr (show y < M+1 by omega))
      rcases List.mem_append.mp hm with H | H
      · exact List.mem_toFinset.mpr H
      · rcases List.mem_cons.mp H with rfl | H
        · omega
        · have := hsep x hx y H
          omega
    have hcard := Finset.card_le_card hdown
    rw [Finset.card_range, List.toFinset_card_of_nodup hdl] at hcard
    exact Finset.mem_range.mpr (by omega)
  have hset : L.toFinset = Finset.range L.length :=
    Finset.eq_of_subset_of_card_le hsubset (by simp [List.toFinset_card_of_nodup hdl])
  have hleft := (List.perm_ext_iff_of_nodup hdl (List.nodup_range (n := L.length))).2
    (fun x => by simpa using (show x ∈ L.toFinset ↔ x ∈ Finset.range L.length by rw [hset]))
  refine ⟨hleft,?_⟩
  have hlen := hp.length_eq
  simp at hlen
  have hlen' : M = L.length + R.length := by omega
  have hp' : (M :: (L ++ R)).Perm (M :: List.range M) := by
    apply List.Perm.trans (List.perm_middle.symm)
    apply hp.trans
    rw [@List.range_succ M]
    exact List.perm_append_comm (l₂ := [M])
  have hright := (hleft.symm.append_right R).trans hp'.cons_inv
  conv_rhs at hright => rw [hlen', List.range_add]
  exact (List.perm_append_left_iff (List.range L.length)).mp (by
    simpa only [Nat.add_comm L.length] using hright)

private theorem avoids_subword {u w : List Nat} (hs : u.Sublist w) (hw : avoids231 w) :
    avoids231 u := (avoids231_iff _).2 fun a b c h => (avoids231_iff _).1 hw a b c (h.trans hs)

private theorem avoids_separated_append {L R : List Nat} (hl : avoids231 L) (hr : avoids231 R)
    (hsep : ∀ a ∈ L, ∀ c ∈ R, a < c) : avoids231 (L ++ R) := by
  apply (avoids231_iff _).2
  intro a b c hs hh
  obtain ⟨s,t,he,hsl,htr⟩ := List.sublist_append_iff.mp hs
  by_cases hs0 : s = []
  · subst s
    exact (avoids231_iff R).1 hr a b c (by simpa [he] using htr) hh
  by_cases ht0 : t = []
  · subst t
    simp only [List.append_nil] at he
    exact (avoids231_iff L).1 hl a b c (he ▸ hsl) hh
  have hh1 := congrArg List.head? he
  have hh2 := congrArg List.getLast? he
  have ha : a = s.head hs0 := by simpa [List.head?_eq_some_head hs0] using hh1
  have hc : c = t.getLast ht0 := by simpa [List.getLast?_eq_some_getLast ht0] using hh2
  have := hsep a (ha ▸ hsl.subset (List.head_mem _)) c (hc ▸ htr.subset (List.getLast_mem _))
  omega

theorem avoids_add (w : List Nat) (k : Nat) : avoids231 (w.map (·+k)) = avoids231 w := by
  apply Bool.eq_iff_iff.mpr
  rw [avoids231_iff, avoids231_iff]
  constructor
  · intro h a b c hs hh
    have hs' : [a+k,b+k,c+k].Sublist (w.map (·+k)) := hs.map (·+k)
    exact h _ _ _ hs' (by omega)
  · intro h a b c hs hh
    have hlow (x : Nat) (hx : x ∈ [a,b,c]) : k ≤ x := by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp (hs.subset hx)
      omega
    have h1 := hlow a (by simp)
    have h2 := hlow b (by simp)
    have h3 := hlow c (by simp)
    have hs' := hs.map (fun x => x-k)
    have hs'' : [a-k,b-k,c-k].Sublist w := by simpa [Function.comp_def] using hs'
    exact h _ _ _ hs'' (by omega)

def language (n : Nat) : Finset (List Nat) :=
  (List.range n).permutations.toFinset.filter (fun w => avoids231 w)

theorem mem_language {w : List Nat} {n : Nat} :
    w ∈ language n ↔ w.Perm (List.range n) ∧ avoids231 w := by
  simp [language, List.mem_permutations]

theorem language_length {w : List Nat} {n : Nat} (hw : w ∈ language n) : w.length = n := by
  simpa using (mem_language.mp hw).1.length_eq

theorem language_lt {w : List Nat} {n : Nat} (hw : w ∈ language n) (x : Nat) (hx : x ∈ w) :
    x < n := List.mem_range.mp ((mem_language.mp hw).1.mem_iff.mp hx)

def parts (n : Nat) : Finset (Nat × (List Nat × List Nat)) :=
  (Finset.range (n+1)).biUnion fun ell =>
    ((language ell) ×ˢ (language (n-ell))).image (fun p => (ell,p))

theorem mem_parts {n ell : Nat} {L R : List Nat} :
    (ell,L,R) ∈ parts n ↔ ell ≤ n ∧ L ∈ language ell ∧ R ∈ language (n-ell) := by
  simp [parts]

def assemble (n : Nat) (p : Nat × (List Nat × List Nat)) : List Nat :=
  p.2.1 ++ n :: p.2.2.map (·+p.1)

theorem language_succ (n : Nat) : language (n+1) = (parts n).image (assemble n) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hp,ha⟩ := mem_language.mp hw
    obtain ⟨L,R,rfl,_⟩ := List.eq_append_cons_of_mem (hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n)))
    have hh := hp.length_eq
    simp at hh
    obtain ⟨hpl,hpr⟩ := forced_alphabets hp ha
    have hrlen : R.length = n-L.length := by omega
    let B := R.map (·-L.length)
    have he : B.map (·+L.length) = R := by
      change (R.map _).map _ = R
      rw [List.map_map]
      conv_rhs => rw [← List.map_id R]
      apply List.map_inj_left.mpr
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp (hpr.mem_iff.mp hx)
      simp
    refine Finset.mem_image.mpr ⟨(L.length,L,B),mem_parts.mpr ⟨by omega,?_,?_⟩,?_⟩
    · exact mem_language.mpr ⟨hpl,avoids_subword (List.sublist_append_left ..) ha⟩
    · apply mem_language.mpr
      constructor
      · have h := hpr.map (fun x => x-L.length)
        simpa [B,Function.comp_def,hrlen] using h
      · rw [← avoids_add B L.length, he]
        apply avoids_subword _ ha
        exact ((List.Sublist.refl R).cons n).trans (List.sublist_append_right ..)
    · simp [assemble,he]
  · rintro hw
    obtain ⟨⟨ell,L,R⟩,hm,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hell,hl,hr⟩ := mem_parts.mp hm
    have hpl := (mem_language.mp hl).1
    have hpr := (mem_language.mp hr).1.map (·+ell)
    have hlen : ell+(n-ell)=n := by omega
    have hprange : (L ++ R.map (·+ell)).Perm (List.range n) := by
      conv_rhs => rw [← hlen, List.range_add]
      simpa only [Nat.add_comm ell] using hpl.append hpr
    apply mem_language.mpr
    constructor
    · apply List.perm_middle.trans ((hprange.cons n).trans _)
      rw [@List.range_succ n]
      exact List.perm_append_comm (l₁ := [n])
    · apply avoids_separated_append (mem_language.mp hl).2
      · apply (avoids231_iff _).2
        intro a b c hs hbad
        cases hs with
        | cons _ hs => exact (avoids231_iff _).1 (by simpa [avoids_add] using (mem_language.mp hr).2) a b c hs hbad
        | cons_cons _ hs =>
          obtain ⟨x,hx,he⟩ := List.mem_map.mp (hs.subset (show b ∈ [b,c] by simp))
          have := language_lt hr x hx
          omega
      · intro a ha c hc
        have hlow := language_lt hl a ha
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
          omega

theorem assemble_injOn (n : Nat) : Set.InjOn (assemble n) (parts n : Set _) := by
  rintro ⟨i,L,R⟩ hx ⟨j,U,V⟩ hy he
  obtain ⟨hi,hl,_⟩ := mem_parts.mp hx
  obtain ⟨hj,hu,_⟩ := mem_parts.mp hy
  have h1 : n ∉ L := fun h => by have := language_lt hl n h; omega
  have h2 : n ∉ U := fun h => by have := language_lt hu n h; omega
  have hidx := congrArg (fun w : List Nat => w.idxOf n) he
  have hij : i = j := by simpa [assemble,List.idxOf_append,h1,h2,language_length hl,language_length hu] using hidx
  subst j
  have hsz := (language_length hl).trans (language_length hu).symm
  change L ++ n :: R.map (·+i) = U ++ n :: V.map (·+i) at he
  have hlr := List.append_inj_left he hsz
  have hrr := (List.cons.inj (List.append_inj_right he hsz)).2
  have hRV : R = V := by simpa [Function.comp_def] using congrArg (List.map (fun x => x-i)) hrr
  simp [hlr,hRV]

/-- Sum of any observable of the terminal stack height and inversion number.
An observable can assign zero to all failed readings. -/
def markSum (n : Nat) (f : Option Nat → Nat → Nat) : Nat :=
  ∑ w ∈ language n, f (stackHeight w) (inversions w)

def combine (ell : Nat) (a b : Option Nat) : Option Nat :=
  if ell = 0 then b.map (·+1) else a.bind fun h =>
    if 2 ≤ h then b.map (fun k => h-1+k) else none

private theorem mark_assembled {n ell : Nat} {L R : List Nat} (he : ell ≤ n)
    (hl : L ∈ language ell) (hr : R ∈ language (n-ell)) :
    stackHeight (assemble n (ell,L,R)) = combine ell (stackHeight L) (stackHeight R) ∧
    inversions (assemble n (ell,L,R)) = inversions L + inversions R + (n-ell) := by
  have hL (x : Nat) (hx : x ∈ L) : x < n := by have := language_lt hl x hx; omega
  have hR (x : Nat) (hx : x ∈ R.map (·+ell)) : x < n := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := language_lt hr y hy
    omega
  have hsep (a : Nat) (ha : a ∈ L) (b : Nat) (hb : b ∈ R.map (·+ell)) : a < b := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have := language_lt hl a ha
    omega
  have hnil : L = [] ↔ ell = 0 := by rw [← language_length hl, List.length_eq_zero_iff]
  constructor
  · unfold assemble combine
    rw [stackHeight_split _ _ _ hL hR, stackHeight_add, if_congr hnil rfl rfl]
  · change inversions (L ++ n :: R.map (·+ell)) = _
    rw [inversions_split _ _ _ hL hR hsep, inversions_add, List.length_map, language_length hr]

theorem markSum_zero (f : Option Nat → Nat → Nat) : markSum 0 f = f (some 0) 0 := by
  have hz : language 0 = {[]} := by
    ext w
    simp only [mem_language, List.range_zero, List.perm_nil, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ rfl⟩⟩
  simp [markSum,hz]
  rfl

/-- Sum a function of the whole word over all avoiders through the unique
maximum split. The coefficient semiring can in particular be a polynomial ring. -/
theorem sum_language_succ {K : Type*} [AddCommMonoid K] (n : Nat) (f : List Nat → K) :
    ∑ w ∈ language (n+1), f w =
      ∑ ell ∈ Finset.range (n+1), ∑ L ∈ language ell, ∑ R ∈ language (n-ell),
        f (assemble n (ell,L,R)) := by
  rw [language_succ, Finset.sum_image (assemble_injOn n)]
  unfold parts
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro ell _
    rw [Finset.sum_image, Finset.sum_product]
    intro x _ y _ h
    exact (Prod.mk.inj h).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hj
    exact hij (Prod.mk.inj h).1.symm

/-- Unconditional finite recurrence on size for the joint marked sums. The
children range over all standardized avoiders independently; neither child
has to be an accepted final output. -/
theorem markSum_succ (n : Nat) (f : Option Nat → Nat → Nat) :
    markSum (n+1) f = ∑ ell ∈ Finset.range (n+1),
      markSum ell (fun a i => markSum (n-ell) (fun b j =>
        f (combine ell a b) (i+j+(n-ell)))) := by
  unfold markSum
  rw [sum_language_succ]
  apply Finset.sum_congr rfl
  intro ell he
  apply Finset.sum_congr rfl
  intro L hL
  apply Finset.sum_congr rfl
  intro R hR
  obtain ⟨ha,hi⟩ := mark_assembled (Nat.le_of_lt_succ (Finset.mem_range.mp he)) hL hR
  rw [ha,hi]

theorem word_perm_range {n : Nat} (p : Equiv.Perm (Fin n)) : (word p).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup (word_nodup p) List.nodup_range).mpr
  intro x
  constructor
  · intro hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact List.mem_range.mpr (p i).isLt
  · intro hx
    let v : Fin n := ⟨x,List.mem_range.mp hx⟩
    obtain ⟨i,hi⟩ := p.surjective v
    exact List.mem_ofFn.mpr ⟨i,congrArg Fin.val hi⟩

theorem family_words {n : Nat} (hn : 0 < n) :
    (family n).image word = (language n).filter (fun w => stackHeight w = some 1) := by
  ext w
  constructor
  · rintro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    rw [family_eq_reading hn] at hp
    obtain ⟨ha,hs⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨mem_language.mpr ⟨word_perm_range p,ha⟩,hs⟩
  · intro h
    obtain ⟨hw,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,ha⟩ := mem_language.mp hw
    obtain ⟨q,hq⟩ := physical_of_reordering (Equiv.refl (Fin n)) (hp.trans (word_perm_range _).symm)
    apply Finset.mem_image.mpr ⟨q,?_,hq⟩
    rw [family_eq_reading hn]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq ▸ And.intro ha hs⟩

/-- The actual uniform-family numerator and denominator are two evaluations of
the same jointly marked recurrence. -/
theorem sum_family_eq_markSum {n : Nat} (hn : 0 < n) (g : Nat → Nat) :
    (∑ p ∈ family n, g (Concentration.inversionCount p)) =
      markSum n (fun h i => if h = some 1 then g i else 0) := by
  classical
  unfold markSum
  rw [← Finset.sum_filter, ← family_words hn,Finset.sum_image word_injective.injOn]
  simp only [inversions_word]

theorem family_card_eq_markSum {n : Nat} (hn : 0 < n) :
    (family n).card = markSum n (fun h _ => if h = some 1 then 1 else 0) := by
  simpa using sum_family_eq_markSum hn (fun _ => 1)

theorem inversionTotal_eq_markSum {n : Nat} (hn : 0 < n) :
    inversionTotal n = markSum n (fun h i => if h = some 1 then i else 0) :=
  sum_family_eq_markSum hn id

/-- Evaluation by maximum splits alone, without enumerating permutations or
computing any West fiber. -/
def recursiveSum : (n : Nat) → (Option Nat → Nat → Nat) → Nat
  | 0, f => f (some 0) 0
  | n+1, f => ∑ i : Fin (n+1), recursiveSum i.val (fun a x =>
      recursiveSum (n-i.val) (fun b y => f (combine i.val a b) (x+y+(n-i.val))))
termination_by n _ => n
decreasing_by all_goals omega

theorem recursiveSum_correct (n : Nat) (f : Option Nat → Nat → Nat) :
    recursiveSum n f = markSum n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    cases n with
    | zero => rw [recursiveSum,markSum_zero]
    | succ n =>
      rw [recursiveSum,markSum_succ, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt]
      congr 1
      funext a x
      exact ih (n-i.val) (by omega) _

theorem physical_moments_recursive {n : Nat} (hn : 0 < n) :
    ((family n).card, inversionTotal n) =
      (recursiveSum n (fun h _ => if h = some 1 then 1 else 0),
       recursiveSum n (fun h i => if h = some 1 then i else 0)) := by
  rw [recursiveSum_correct,recursiveSum_correct,family_card_eq_markSum hn,inversionTotal_eq_markSum hn]

section Catalytic

variable {K : Type*} [CommSemiring K]

/-- A failed reading contributes zero; a successful reading contributes a
monomial whose exponent is the number of surviving trees. -/
def heightWeight (u : K) : Option Nat → K
  | none => 0
  | some h => u ^ h

def leftWeight (u : K) (ell : Nat) (a : Option Nat) : K :=
  if ell = 0 then u else
    match a with
    | some h => if 2 ≤ h then u^(h-1) else 0
    | none => 0

theorem heightWeight_combine (u : K) (ell : Nat) (a b : Option Nat) :
    heightWeight u (combine ell a b) = leftWeight u ell a * heightWeight u b := by
  by_cases e : ell = 0
  · cases b <;> simp [combine,leftWeight,heightWeight,e,pow_succ,mul_comm u]
  · cases a with
    | none => simp [combine,leftWeight,heightWeight,e]
    | some h =>
      by_cases hh : 2 ≤ h <;> cases b <;>
        simp [combine,leftWeight,heightWeight,e,hh,pow_add]

def catalyticCount (n : Nat) (u : K) : K :=
  ∑ w ∈ language n, heightWeight u (stackHeight w)

def catalyticMoment (n : Nat) (u : K) : K :=
  ∑ w ∈ language n, (inversions w : K) * heightWeight u (stackHeight w)

def leftCount (n : Nat) (u : K) : K :=
  ∑ w ∈ language n, leftWeight u n (stackHeight w)

def leftMoment (n : Nat) (u : K) : K :=
  ∑ w ∈ language n, (inversions w : K) * leftWeight u n (stackHeight w)

/-- Size-coefficient convolution for the two actual catalytic enumerators
evaluated at an arbitrary element, including the polynomial indeterminate. -/
theorem catalytic_succ (n : Nat) (u : K) :
    catalyticCount (n+1) u = ∑ ell ∈ Finset.range (n+1),
      leftCount ell u * catalyticCount (n-ell) u ∧
    catalyticMoment (n+1) u = ∑ ell ∈ Finset.range (n+1),
      (leftMoment ell u * catalyticCount (n-ell) u +
       leftCount ell u * catalyticMoment (n-ell) u +
       (↑(n-ell) : K) * leftCount ell u * catalyticCount (n-ell) u) := by
  constructor
  · unfold catalyticCount leftCount
    rw [sum_language_succ]
    apply Finset.sum_congr rfl
    intro ell he
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro L hL
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro R hR
    rw [(mark_assembled (Nat.le_of_lt_succ (Finset.mem_range.mp he)) hL hR).1, heightWeight_combine]
  · unfold catalyticMoment catalyticCount leftMoment leftCount
    rw [sum_language_succ]
    apply Finset.sum_congr rfl
    intro ell he
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro L hL
    apply Finset.sum_congr rfl
    intro R hR
    obtain ⟨ha,hi⟩ := mark_assembled (Nat.le_of_lt_succ (Finset.mem_range.mp he)) hL hR
    rw [ha,hi,heightWeight_combine,Nat.cast_add,Nat.cast_add]
    ring

theorem height_zero_iff (w : List Nat) : stackHeight w = some 0 ↔ w = [] := by
  constructor
  · intro h
    cases hr : readWord w with
    | none => simp [stackHeight,hr] at h
    | some s =>
      have hs : s = [] := List.length_eq_zero_iff.mp (by simpa [stackHeight,hr] using h)
      obtain ⟨gs,hgs,_,hp⟩ := witness_run (wordActions w) [] (by simp) hr
      have hg : gs = [] := by simpa [hs] using hgs
      simpa [hg,forestPost,wordActions,actionsAfter_map_value] using hp.symm
  · rintro rfl
    rfl

private theorem split_weight (u : K) (n : Nat) (hn : 0 < n) (w : List Nat) (hw : w ∈ language n) :
    heightWeight u (stackHeight w) = u * leftWeight u n (stackHeight w) +
      if stackHeight w = some 1 then u else 0 := by
  have hne : n ≠ 0 := by omega
  cases h : stackHeight w with
  | none => simp [heightWeight,leftWeight,hne]
  | some v =>
    cases v with
    | zero =>
      have he := (height_zero_iff w).1 h
      have hl := language_length hw
      simp [he] at hl
      omega
    | succ v =>
      cases v with
      | zero => simp [heightWeight,leftWeight,hne]
      | succ v => simp [heightWeight,leftWeight,hne,pow_succ,mul_comm u]

private theorem weighted_accepted (n : Nat) (hn : 0 < n) (g : Nat → K) :
    ∑ w ∈ language n, (if stackHeight w = some 1 then g (inversions w) else 0) =
      ∑ p ∈ family n, g (Concentration.inversionCount p) := by
  rw [← Finset.sum_filter, ← family_words hn, Finset.sum_image word_injective.injOn]
  simp only [inversions_word]

private theorem split_catalytic (u : K) (n : Nat) (hn : 0 < n) (g : Nat → K) :
    ∑ w ∈ language n, g (inversions w) * heightWeight u (stackHeight w) =
      u * (∑ w ∈ language n, g (inversions w) * leftWeight u n (stackHeight w)) +
      u * ∑ p ∈ family n, g (Concentration.inversionCount p) := by
  rw [← weighted_accepted n hn g,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  rw [split_weight u n hn w hw]
  split <;> ring

/-- Removing one surviving tree for a nonempty left factor discards precisely
the physical family, and its actual inversion total in the marked identity. -/
theorem catalytic_left (n : Nat) (hn : 0 < n) (u : K) :
    catalyticCount n u = u * leftCount n u + u * ((family n).card : K) ∧
    catalyticMoment n u = u * leftMoment n u + u * (inversionTotal n : K) := by
  constructor
  · simpa [catalyticCount,leftCount] using split_catalytic u n hn (fun _ => 1)
  · simpa [catalyticMoment,leftMoment,inversionTotal,Nat.cast_sum] using
      split_catalytic u n hn (fun i => (i : K))

theorem catalytic_zero (u : K) :
    catalyticCount 0 u = 1 ∧ catalyticMoment 0 u = 0 ∧ leftCount 0 u = u ∧ leftMoment 0 u = 0 := by
  have hz : language 0 = {[]} := by
    ext w
    simp only [mem_language, List.range_zero, List.perm_nil, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ rfl⟩⟩
  have hst : stackHeight [] = some 0 := rfl
  simp [catalyticCount,catalyticMoment,leftCount,leftMoment,hz,hst,leftWeight,heightWeight,inversions]

end Catalytic

section Series
open PowerSeries

variable {K : Type*} [CommSemiring K]

noncomputable def countSeries (u : K) : PowerSeries K := mk (fun n => catalyticCount n u)
noncomputable def momentSeries (u : K) : PowerSeries K := mk (fun n => catalyticMoment n u)
noncomputable def leftCountSeries (u : K) : PowerSeries K := mk (fun n => leftCount n u)
noncomputable def leftMomentSeries (u : K) : PowerSeries K := mk (fun n => leftMoment n u)

/-- The size-zero permutation is excluded: positive-size unique outputs are
exactly the coefficient of height one in the catalytic series. -/
noncomputable def physicalCountSeries : PowerSeries K :=
  mk (fun n => if n = 0 then 0 else ((family n).card : K))
noncomputable def physicalMomentSeries : PowerSeries K :=
  mk (fun n => if n = 0 then 0 else (inversionTotal n : K))

private theorem coeff_product_range (a b : PowerSeries K) (n : Nat) :
    coeff n (a*b) = ∑ ell ∈ Finset.range (n+1), coeff ell a * coeff (n-ell) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coeff_size_derivative (a : PowerSeries K) (n : Nat) :
    coeff n (X * derivative a) = n * coeff n a := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative]; simp [mul_comm]

/-- The two catalytic equations and their left-factor equations as identities
of formal series, with the two physical one-tree series as boundary terms. -/
theorem physical_catalytic_equations (u : K) :
    countSeries u = 1 + X * (leftCountSeries u * countSeries u) ∧
    momentSeries u = X * (leftMomentSeries u * countSeries u +
      leftCountSeries u * momentSeries u + leftCountSeries u * (X * derivative (countSeries u))) ∧
    countSeries u + C (u*u) = 1 + C u * (leftCountSeries u + physicalCountSeries) ∧
    momentSeries u = C u * (leftMomentSeries u + physicalMomentSeries) := by
  obtain ⟨hF,hG,hA,hI⟩ := catalytic_zero u
  refine ⟨?_,?_,?_,?_⟩
  · ext n
    cases n with
    | zero => simp [countSeries,hF]
    | succ n =>
      rw [map_add,coeff_succ_X_mul,coeff_product_range]
      simpa [countSeries,leftCountSeries,coeff_one] using (catalytic_succ n u).1
  · ext n
    cases n with
    | zero => simp [momentSeries,hG]
    | succ n =>
      rw [coeff_succ_X_mul,map_add,map_add,coeff_product_range,coeff_product_range,
        coeff_product_range,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      simp only [momentSeries,leftMomentSeries,leftCountSeries,countSeries,coeff_size_derivative,coeff_mk]
      convert (catalytic_succ n u).2 using 1
      apply Finset.sum_congr rfl
      intro ell _
      ring
  · ext n
    cases n with
    | zero =>
      simp [countSeries,leftCountSeries,physicalCountSeries,hF,hA]
    | succ n =>
      simpa [countSeries,leftCountSeries,physicalCountSeries,coeff_C_mul,coeff_C,coeff_one,mul_add]
        using (catalytic_left (n+1) (by omega) u).1
  · ext n
    cases n with
    | zero => simp [momentSeries,leftMomentSeries,physicalMomentSeries,coeff_C_mul,hG,hI]
    | succ n =>
      simpa [momentSeries,leftMomentSeries,physicalMomentSeries,coeff_C_mul,mul_add]
        using (catalytic_left (n+1) (by omega) u).2

end Series

/-- The polynomial kernel and the marked kernel relation before substituting
the critical root. All four series in the conclusion are actual enumerators. -/
theorem physical_kernel_identities {K : Type*} [CommRing K] (u : K) :
    let z : PowerSeries K := PowerSeries.X
    let v : PowerSeries K := PowerSeries.C u
    let F := countSeries u
    let G := momentSeries u
    let f : PowerSeries K := physicalCountSeries
    let g : PowerSeries K := physicalMomentSeries
    let B := v + z + z*f*v - z*v^2
    z*F^2 - B*F + v = 0 ∧
      (B - 2*z*F)*G + z*v*g*F -
      z*(F+v^2-1-v*f)*(z*PowerSeries.derivative F) = 0 := by
  dsimp only
  obtain ⟨hF,hG,hL,hI⟩ := physical_catalytic_equations u
  rw [map_mul] at hL
  constructor
  · linear_combination PowerSeries.X * (countSeries u) * hL - (PowerSeries.C u) * hF
  · linear_combination (PowerSeries.C u) * hG -
      PowerSeries.X * (countSeries u) * hI -
      PowerSeries.X * (momentSeries u + PowerSeries.X * PowerSeries.derivative (countSeries u)) * hL

theorem conditional_diagonal
    (h : Filter.Tendsto (fun m : Nat =>
      ((inversionTotal (2*m+1) : ℝ) / (family (2*m+1)).card) / ((2*m+1 : Nat) : ℝ)^2)
        Filter.atTop (nhds 0)) :
    ∀ V ∈ nhds (Empirical.graphLaw Empirical.diagonal), Filter.Tendsto
      (fun m : Nat => (Empirical.uniformLaw (family (2*m+1)) (family_nonempty m)).toMeasure.real
        {p | Empirical.squarePermuton p ∉ V}) Filter.atTop (nhds 0) := by
  apply Empirical.uniform_square_diagonal (fun m => 2*m)
    (Filter.tendsto_atTop_mono (fun m => by dsimp; omega) Filter.tendsto_id) _ family_nonempty
  simpa [inversionTotal, Nat.cast_sum] using h

/-- The only remaining hypothesis here is numerical and refers solely to a
recursion on natural numbers. The conclusion concerns the genuine random
permuton with uniform mass on each square of the physical permutation. -/
theorem diagonal_of_recursive_moments
    (h : Filter.Tendsto (fun m : Nat =>
      ((recursiveSum (2*m+1) (fun h i => if h = some 1 then i else 0) : ℝ) /
        recursiveSum (2*m+1) (fun h _ => if h = some 1 then 1 else 0)) /
        ((2*m+1 : Nat) : ℝ)^2) Filter.atTop (nhds 0)) :
    ∀ V ∈ nhds (Empirical.graphLaw Empirical.diagonal), Filter.Tendsto
      (fun m : Nat => (Empirical.uniformLaw (family (2*m+1)) (family_nonempty m)).toMeasure.real
        {p | Empirical.squarePermuton p ∉ V}) Filter.atTop (nhds 0) := by
  apply conditional_diagonal
  have he (m : Nat) := physical_moments_recursive (n := 2*m+1) (by omega)
  have hcard (m : Nat) := congrArg Prod.fst (he m)
  have hinv (m : Nat) := congrArg Prod.snd (he m)
  dsimp only at hcard hinv
  simpa only [hcard,hinv] using h

end Defant

end Unique231
