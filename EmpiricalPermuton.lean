module

public import DiagonalConcentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Weak permuton limits from pair counts
The probability laws below are measures on the ambient real plane. The square
permuton uses normalized area in each occupied square. Convergence in probability
is expressed by the probability of leaving each neighborhood in the weak topology.

The last two results take a finite family at each odd size and its first-moment
limit as input. Establishing this limit for the two uniquely sorted avoidance
families requires their class-specific enumeration and coefficient asymptotics.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology Interval ENNReal NNReal
noncomputable section

namespace Unique231.Empirical

abbrev Plane := ℝ × ℝ

/-- A finite empirical probability measure, each of the n+1 atoms having equal mass. -/
def atoms {n : ℕ} (x : Fin (n+1) → Plane) : ProbabilityMeasure Plane :=
  ⟨((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i), ⟨by
    simp [ENNReal.inv_mul_cancel]⟩⟩

theorem integral_atoms {n : ℕ} (x : Fin (n+1) → Plane) (f : Plane → ℝ) :
    ∫ z, f z ∂(atoms x) = (∑ i, f (x i)) / (n+1 : ℕ) := by
  change ∫ z, f z ∂(((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [div_eq_inv_mul, ENNReal.toReal_add]
  · intros
    exact integrable_dirac (by simp)

/-- The law of the image of a uniform point of [0,1]. -/
def graphLaw (q : ℝ → Plane) : ProbabilityMeasure Plane :=
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  μ.toProbabilityMeasure.map q

theorem integral_graphLaw (q : ℝ → Plane) (hq : Continuous q) {f : Plane → ℝ}
    (hf : Continuous f) :
    ∫ z, f z ∂(graphLaw q) = ∫ t in (0:ℝ)..1, f (q t) := by
  change ∫ z, f z ∂(Measure.map q (volume.restrict (Ioc 0 1))) = _
  rw [integral_map hq.measurable.aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le (by norm_num)]

/-- Midpoints of the uniform grid; using midpoints makes reflection exact. -/
def midpoint (n k : ℕ) : ℝ := (k + 1/2) * (n + 1 : ℝ)⁻¹

/-- Quantitative midpoint quadrature for an arbitrary Lipschitz real test. -/
theorem midpoint_error {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (n : ℕ) :
    |(∑ i : Fin (n+1), g (midpoint n i)) / (n+1 : ℝ) - ∫ t in (0:ℝ)..1, g t| ≤
      K / (n+1 : ℝ) := by
  let d : ℝ := (n+1 : ℝ)⁻¹
  let a : ℕ → ℝ := fun k => k*d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hlen (k : ℕ) : a (k+1) - a k = d := by simp [a, add_mul]
  have hinc (k : ℕ) : a k ≤ a (k+1) := by linarith [hlen k]
  have localError (k : ℕ) :
      |g (midpoint n k)*d - ∫ t in a k..a (k+1), g t| ≤ (K*d)*d := by
    have hr (t : ℝ) (ht : t ∈ Set.uIoc (a k) (a (k+1))) :
        ‖g (midpoint n k) - g t‖ ≤ K*d := by
      rw [Set.uIoc_of_le (hinc k)] at ht
      have hmid : midpoint n k = a k + d/2 := by simp [midpoint, a, d, add_mul]; ring
      calc
        _ ≤ K*|midpoint n k-t| := hg.dist_le_mul _ _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
          rw [abs_le, hmid]
          constructor <;> linarith [ht.1, ht.2, hlen k]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hr
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hg.continuous.intervalIntegrable ..),
      intervalIntegral.integral_const, hlen, abs_of_nonneg hd] at h
    simpa [Real.norm_eq_abs, mul_comm, smul_eq_mul] using h
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n+1)
    (fun k _ => hg.continuous.intervalIntegrable (μ := volume) (a k) (a (k+1)))
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a (n+1) = 1 := by dsimp [a,d]; push_cast; field_simp
  rw [ha0, ha1] at hi
  rw [← hi, Fin.sum_univ_eq_sum_range (fun k => g (midpoint n k))]
  change |(∑ k ∈ range (n+1), g (midpoint n k))*d - _| ≤ _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range (n+1), (K*d)*d := Finset.sum_le_sum (fun k _ => localError k)
    _ = _ := by simp [d]; field_simp

/-- Comparison of empirical integrals with the uniform parametrized curve. -/
theorem graph_error {n : ℕ} (x : Fin (n+1) → Plane) {q : ℝ → Plane} {f : Plane → ℝ}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hq : LipschitzWith L q) :
    |(∫ z, f z ∂(atoms x)) - ∫ z, f z ∂(graphLaw q)| ≤
      K * ((∑ i, dist (x i) (q (midpoint n i))) / (n+1 : ℝ)) +
        (K * L : ℝ) / (n+1 : ℝ) := by
  rw [integral_atoms, integral_graphLaw q hq.continuous hf.continuous, Nat.cast_add, Nat.cast_one]
  apply (abs_sub_le _ ((∑ i : Fin (n+1), f (q (midpoint n i))) / (n+1 : ℝ)) _).trans
  apply add_le_add
  · rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n+1 : ℝ)),
      ← Finset.sum_sub_distrib, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hf.dist_le_mul _ _))
  · simpa [Function.comp_def] using midpoint_error (hf.comp hq) n

/-- Mean distance from a midpoint sample of a Lipschitz curve determines the weak limit. -/
theorem tendsto_atoms_on_graph_along (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (x : (n : ℕ) → Fin (s n+1) → Plane) {q : ℝ → Plane}
    {L : ℝ≥0} (hq : LipschitzWith L q)
    (hd : Tendsto (fun n => (∑ i, dist (x n i) (q (midpoint (s n) i))) / (s n+1 : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => atoms (x n)) atTop (𝓝 (graphLaw q)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f _hf ⟨K, hK⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => graph_error (x n) hK hq)
  simpa [div_eq_mul_inv] using (hd.const_mul (K:ℝ)).add ((hi.comp hs).const_mul ((K:ℝ) * L))

/-- The physical diagram places one point at each occupied square's center. -/
def diagram {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : Plane :=
  (midpoint n i, midpoint n (p i))

def diagonal (t : ℝ) : Plane := (t,t)
def antidiagonal (t : ℝ) : Plane := (t,1-t)

private theorem diagonal_lip : LipschitzWith 1 diagonal := by
  intro x y
  simp [diagonal, Prod.edist_eq]

private theorem antidiagonal_lip : LipschitzWith 1 antidiagonal := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [antidiagonal, Prod.dist_eq, Real.dist_eq, abs_sub_comm]
  rw [show 1 - (1 - x + y) = x - y by ring]

private theorem midpoint_reverse {n : ℕ} (i : Fin (n+1)) :
    midpoint n i.rev = 1 - midpoint n i := by
  have hn : i.rev.val + i.val = n := by
    simp only [Fin.val_rev]; omega
  have hz : (i.rev.val:ℝ) + i.val = n := by exact_mod_cast hn
  unfold midpoint
  field_simp
  linarith

private theorem sample_gap {n : ℕ} (i j : Fin (n+1)) :
    |midpoint n j-midpoint n i| = (Concentration.gap i j : ℝ) / (n+1 : ℝ) := by
  simp only [midpoint, ← sub_mul, add_sub_add_right_eq_sub, abs_mul]
  rw [abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (n+1:ℝ)))]
  rw [div_eq_mul_inv]
  congr 1
  rcases le_total i.val j.val with h | h
  · rw [Concentration.gap, Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h,
      abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr (show (i:ℝ) ≤ j by exact_mod_cast h)))]
  · simp only [Concentration.gap, Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]
    rw [abs_of_nonpos (sub_nonpos.mpr (show (j.val:ℝ) ≤ i.val by exact_mod_cast h))]
    ring

private theorem diag_dist {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    dist (diagram p i) (diagonal (midpoint n i)) =
    (Concentration.gap i (p i) : ℝ) / (n+1 : ℝ) := by
  rw [diagram, diagonal, dist_prod_same_left, Real.dist_eq, sample_gap]

theorem mean_diagonal_distance {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    (∑ i, dist (diagram p i) (diagonal (midpoint n i))) / (n+1 : ℝ) ≤
      2 * ((Concentration.inversionCount p : ℝ) / (n+1 : ℝ)^2) := by
  simp_rw [diag_dist]
  rw [← Finset.sum_div, div_div, ← sq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Concentration.total_gap_le p

private theorem anti_dist {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    dist (diagram p i) (antidiagonal (midpoint n i)) =
      dist (diagram (p.trans Fin.revPerm) i) (diagonal (midpoint n i)) := by
  change dist (_,_) (_,_) = dist (_,midpoint n (p i).rev.val) (_,_)
  simp only [dist_prod_same_left, Real.dist_eq, midpoint_reverse]
  rw [← abs_neg (midpoint n (p i) - (1 - midpoint n i))]
  congr 1
  ring

theorem mean_antidiagonal_distance {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    (∑ i, dist (diagram p i) (antidiagonal (midpoint n i))) / (n+1 : ℝ) ≤
      2 * ((Concentration.increasingCount p : ℝ) / (n+1 : ℝ)^2) := by
  simp_rw [anti_dist, ← Concentration.reflected_inversions p]
  exact mean_diagonal_distance (p.trans Fin.revPerm)

/-- Weak convergence in Mathlib's probability-measure topology, for a sequence of physical
permutations with subquadratic inversion counts. -/
theorem empirical_diagonal (p : (n : ℕ) → Equiv.Perm (Fin (n+1)))
    (hinv : Tendsto (fun n => (Concentration.inversionCount (p n) : ℝ) / (n+1 : ℝ)^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => atoms (diagram (p n))) atTop (𝓝 (graphLaw diagonal)) := by
  apply tendsto_atoms_on_graph_along id tendsto_id _ diagonal_lip
  apply squeeze_zero (fun n => by positivity) (fun n => mean_diagonal_distance (p n))
  simpa using hinv.const_mul 2

/-- Reflected counterpart for physical permutations with subquadratic increasing-pair counts. -/
theorem empirical_antidiagonal (p : (n : ℕ) → Equiv.Perm (Fin (n+1)))
    (hinc : Tendsto (fun n => (Concentration.increasingCount (p n) : ℝ) / (n+1 : ℝ)^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => atoms (diagram (p n))) atTop (𝓝 (graphLaw antidiagonal)) := by
  apply tendsto_atoms_on_graph_along id tendsto_id _ antidiagonal_lip
  apply squeeze_zero (fun n => by positivity) (fun n => mean_antidiagonal_distance (p n))
  simpa using hinc.const_mul 2

/-- Two independent uniform coordinates within a cell. -/
abbrev UnitSquare := Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1

def inCell {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) (u : UnitSquare) : Plane :=
  ((i.val + (u.1:ℝ)) / (n+1 : ℝ), ((p i).val + (u.2:ℝ)) / (n+1 : ℝ))

private theorem continuous_inCell {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    Continuous (inCell p i) := by unfold inCell; fun_prop

/-- Equal mixture of the affine images of uniform area in the occupied cells. -/
def squarePermuton {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : ProbabilityMeasure Plane :=
  ⟨((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.map (inCell p i) (volume : Measure UnitSquare),
    ⟨by simp [ENNReal.inv_mul_cancel]⟩⟩

theorem integral_squarePermuton {n : ℕ} (p : Equiv.Perm (Fin (n+1))) {f : Plane → ℝ}
    (hf : Continuous f) :
    ∫ z, f z ∂(squarePermuton p) =
      (∑ i, ∫ u : UnitSquare, f (inCell p i u)) / (n+1 : ℝ) := by
  change ∫ z, f z ∂(((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.map _ _) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp_rw [integral_map (continuous_inCell p _).measurable.aemeasurable hf.aestronglyMeasurable]
    simp [div_eq_inv_mul, ENNReal.toReal_add]
  · intro i _
    refine (integrable_map_measure hf.aestronglyMeasurable
      (continuous_inCell p i).measurable.aemeasurable).2 ?_
    exact (hf.comp (continuous_inCell p i)).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem inCell_center {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1))
    (u : UnitSquare) : dist (inCell p i u) (diagram p i) ≤ (n+1 : ℝ)⁻¹ := by
  have side (j : Fin (n+1)) (v : Set.Icc (0:ℝ) 1) :
      |(j.val + (v:ℝ)) / (n+1:ℝ) - midpoint n j| ≤ (n+1:ℝ)⁻¹ := by
    rw [midpoint, div_eq_mul_inv, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ)⁻¹)]
    have hv : |(j.val + (v:ℝ)) - (j.val + 1/2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [v.property.1, v.property.2]
    simpa using mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (n+1:ℝ)⁻¹)
  simpa [inCell, diagram, Prod.dist_eq, Real.dist_eq] using
    (show _ ∧ _ from ⟨side i u.1, side (p i) u.2⟩)

theorem square_atom_error {n : ℕ} (p : Equiv.Perm (Fin (n+1))) {K : ℝ≥0} {f : Plane → ℝ}
    (hf : LipschitzWith K f) :
    |(∫ z, f z ∂(squarePermuton p)) - ∫ z, f z ∂(atoms (diagram p))| ≤ K / (n+1 : ℝ) := by
  rw [integral_squarePermuton p hf.continuous, integral_atoms, Nat.cast_add, Nat.cast_one,
    ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n+1 : ℝ)), ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb (i : Fin (n+1)) :
      |(∫ u : UnitSquare, f (inCell p i u)) - f (diagram p i)| ≤ K / (n+1:ℝ) := by
    have hi : Integrable (fun u => f (inCell p i u)) (volume : Measure UnitSquare) :=
      (hf.continuous.comp (continuous_inCell p i)).integrable_of_hasCompactSupport
      (μ := (volume : Measure UnitSquare)) (.of_compactSpace _)
    calc
      _ = |∫ u : UnitSquare, (f (inCell p i u) - f (diagram p i))| := by
        rw [integral_sub hi (integrable_const _)]; simp
      _ ≤ ∫ u : UnitSquare, |f (inCell p i u) - f (diagram p i)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ : UnitSquare, (K / (n+1 : ℝ) : ℝ) := by
        apply integral_mono (hi.sub (integrable_const _)).abs (integrable_const _)
        intro u
        exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (inCell_center p i u) K.coe_nonneg)
      _ = _ := by simp
  calc
    _ ≤ ∑ _i : Fin (n+1), ((K:ℝ)/(n+1:ℝ)) := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp; field_simp

/-- Smoothing an empirical diagram uniformly within its own squares preserves every weak limit. -/
theorem square_of_empirical_along (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (p : (n : ℕ) → Equiv.Perm (Fin (s n+1)))
    {ν : ProbabilityMeasure Plane} (he : Tendsto (fun n => atoms (diagram (p n))) atTop (𝓝 ν)) :
    Tendsto (fun n => squarePermuton (p n)) atTop (𝓝 ν) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at he ⊢
  rintro f hfb ⟨K,hK⟩
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun n => (∫ z, f z ∂(squarePermuton (p n))) -
      ∫ z, f z ∂(atoms (diagram (p n)))) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => square_atom_error (p n) hK)
    simpa [div_eq_mul_inv] using (hi.comp hs).const_mul (K:ℝ)
  simpa using hz.add (he f hfb ⟨K,hK⟩)

theorem square_diagonal (p : (n : ℕ) → Equiv.Perm (Fin (n+1)))
    (h : Tendsto (fun n => (Concentration.inversionCount (p n) : ℝ) / (n+1 : ℝ)^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => squarePermuton (p n)) atTop (𝓝 (graphLaw diagonal)) :=
  square_of_empirical_along id tendsto_id p (empirical_diagonal p h)

theorem square_antidiagonal (p : (n : ℕ) → Equiv.Perm (Fin (n+1)))
    (h : Tendsto (fun n => (Concentration.increasingCount (p n) : ℝ) / (n+1 : ℝ)^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => squarePermuton (p n)) atTop (𝓝 (graphLaw antidiagonal)) :=
  square_of_empirical_along id tendsto_id p (empirical_antidiagonal p h)

/-- A first-moment transfer for random choices from possibly different probability spaces.
The conclusion is convergence in probability expressed with all neighborhoods of the limit. -/
theorem probability_of_mean {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    {Y : Type*} [TopologicalSpace Y] (P : (n : ℕ) → ProbabilityMeasure (A n))
    (b : (n : ℕ) → A n → ℝ) (F : (n : ℕ) → A n → Y) (v : Y)
    (hpos : ∀ n a, 0 ≤ b n a) (base : (n : ℕ) → A n) (hbase : ∀ n, b n (base n) = 0)
    (hint : ∀ n, Integrable (b n) (P n))
    (hmean : Tendsto (fun n => ∫ a, b n a ∂(P n)) atTop (𝓝 0))
    (hdet : ∀ w : (n : ℕ) → A n, Tendsto (fun n => b n (w n)) atTop (𝓝 0) →
      Tendsto (fun n => F n (w n)) atTop (𝓝 v)) :
    ∀ V ∈ 𝓝 v, Tendsto (fun n => (P n : Measure (A n)).real {a | F n a ∉ V}) atTop (𝓝 0) := by
  classical
  intro V hV
  let m n := ∫ a, b n a ∂(P n)
  let e (n : ℕ) := Real.sqrt (m n) + ((n:ℝ)+1)⁻¹
  have hm n : 0 ≤ m n := integral_nonneg (hpos n)
  have hes n : 0 < e n := by dsimp [e]; positivity
  have hs : Tendsto (fun n => Real.sqrt (m n)) atTop (𝓝 0) := by
    simpa [m, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hmean
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have he : Tendsto e atTop (𝓝 0) := by simpa [e] using hs.add hi
  let bad (n : ℕ) := ∃ a : A n, b n a ≤ e n ∧ F n a ∉ V
  let w (n : ℕ) := if h : bad n then h.choose else base n
  have hw n : b n (w n) ≤ e n := by
    by_cases h : bad n
    · simpa [w,h] using h.choose_spec.1
    · simpa [w,h,hbase] using (hes n).le
  have ht := (hdet w (squeeze_zero (fun n => hpos n _) hw he)).eventually hV
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => measureReal_nonneg) _ hs
  filter_upwards [ht] with n hn
  have inc : {a | F n a ∉ V} ⊆ {a | e n ≤ b n a} := by
    intro a ha
    change e n ≤ b n a
    by_contra! h
    have hex : bad n := ⟨a,h.le,ha⟩
    exact hex.choose_spec.2 (by simpa [w,hex] using hn)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (hpos n)) (hint n) (e n)
  have hmul := mul_le_mul_of_nonneg_left (measureReal_mono (μ := (P n : Measure (A n))) inc) (hes n).le
  apply (mul_le_mul_iff_right₀ (hes n)).mp
  refine hmul.trans (hMarkov.trans ?_)
  change m n ≤ e n * (m n).sqrt
  dsimp only [e]
  nlinarith [Real.sq_sqrt (hm n), mul_nonneg (Real.sqrt_nonneg (m n))
    (show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity)]

/-- All subsets of the finite permutation state space are measurable. -/
local instance (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Probability laws on ordinary finite permutations, with the discrete sigma algebra. -/
abbrev PermutationLaw (N : ℕ) := ProbabilityMeasure (Equiv.Perm (Fin N))

/-- Random square permutons converge in probability in the weak topology from a
vanishing mean normalized inversion count. The function s allows sizes 2m+1. -/
theorem random_square_diagonal (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (P : (n : ℕ) → PermutationLaw (s n+1))
    (h : Tendsto (fun n => ∫ p : Equiv.Perm (Fin (s n+1)), (Concentration.inversionCount p : ℝ) /
      (s n+1 : ℝ)^2 ∂(P n)) atTop (𝓝 0)) :
    ∀ V ∈ 𝓝 (graphLaw diagonal), Tendsto
      (fun n => (P n : Measure (Equiv.Perm (Fin (s n+1)))).real {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  refine probability_of_mean P (fun n p => (Concentration.inversionCount p : ℝ) / (s n+1 : ℝ)^2)
    (fun _ p => squarePermuton p) _ (fun _ _ => by positivity) (fun _ => Equiv.refl _) ?_
    (fun _ => Integrable.of_finite) h ?_
  · intro n
    have hn (i j : Fin (s n+1)) : ¬(i < j ∧ j < i) := fun h => (asymm h.1 h.2)
    simp [Concentration.inversionCount, Concentration.pair, hn]
  · intro p hp
    apply square_of_empirical_along s hs p
    apply tendsto_atoms_on_graph_along s hs _ diagonal_lip
    apply squeeze_zero (fun _ => by positivity) (fun n => mean_diagonal_distance (p n))
    simpa using hp.const_mul 2

/-- Random square permutons converge in probability to the antidiagonal from a
vanishing mean normalized increasing-pair count. -/
theorem random_square_antidiagonal (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (P : (n : ℕ) → PermutationLaw (s n+1))
    (h : Tendsto (fun n => ∫ p : Equiv.Perm (Fin (s n+1)), (Concentration.increasingCount p : ℝ) /
      (s n+1 : ℝ)^2 ∂(P n)) atTop (𝓝 0)) :
    ∀ V ∈ 𝓝 (graphLaw antidiagonal), Tendsto
      (fun n => (P n : Measure (Equiv.Perm (Fin (s n+1)))).real {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  refine probability_of_mean P (fun n p => (Concentration.increasingCount p : ℝ) / (s n+1 : ℝ)^2)
    (fun _ p => squarePermuton p) _ (fun _ _ => by positivity) (fun _ => Fin.revPerm) ?_
    (fun _ => Integrable.of_finite) h ?_
  · intro n
    have hn (i j : Fin (s n+1)) : ¬(i < j ∧ j < i) := fun h => (asymm h.1 h.2)
    simp [Concentration.increasingCount, Fin.revPerm, hn]
  · intro p hp
    apply square_of_empirical_along s hs p
    apply tendsto_atoms_on_graph_along s hs _ antidiagonal_lip
    apply squeeze_zero (fun _ => by positivity) (fun n => mean_antidiagonal_distance (p n))
    simpa using hp.const_mul 2

/-- The uniform law on any nonempty finite collection of permutations. -/
def uniformLaw {N : ℕ} (S : Finset (Equiv.Perm (Fin N))) (hS : S.Nonempty) : PermutationLaw N :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ p ∈ S, Measure.dirac p, ⟨by
    have h : S.card ≠ 0 := hS.card_pos.ne'
    simp [ENNReal.inv_mul_cancel, h]⟩⟩

theorem integral_uniformLaw {N : ℕ} (S : Finset (Equiv.Perm (Fin N))) (hS : S.Nonempty)
    (f : Equiv.Perm (Fin N) → ℝ) :
    ∫ p, f p ∂(uniformLaw S hS) = (∑ p ∈ S, f p) / S.card := by
  change ∫ p, f p ∂((S.card : ℝ≥0∞)⁻¹ • ∑ p ∈ S, Measure.dirac p) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => Integrable.of_finite)]
  simp [div_eq_inv_mul]

/-- Finite-sum formulation for any uniform family, including a family at odd sizes. -/
theorem uniform_square_diagonal (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (S : (n : ℕ) → Finset (Equiv.Perm (Fin (s n+1)))) (hS : ∀ n, (S n).Nonempty)
    (h : Tendsto (fun n => ((∑ p ∈ S n, (Concentration.inversionCount p : ℝ)) /
        (S n).card) / (s n+1 : ℝ)^2) atTop (𝓝 0)) :
    ∀ V ∈ 𝓝 (graphLaw diagonal), Tendsto (fun n =>
      (uniformLaw (S n) (hS n) : Measure (Equiv.Perm (Fin (s n+1)))).real
        {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  apply random_square_diagonal s hs
  simpa only [integral_uniformLaw, ← Finset.sum_div, div_right_comm _ ((s _ + 1 : ℝ)^2)] using h

theorem uniform_square_antidiagonal (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (S : (n : ℕ) → Finset (Equiv.Perm (Fin (s n+1)))) (hS : ∀ n, (S n).Nonempty)
    (h : Tendsto (fun n => ((∑ p ∈ S n, (Concentration.increasingCount p : ℝ)) /
        (S n).card) / (s n+1 : ℝ)^2) atTop (𝓝 0)) :
    ∀ V ∈ 𝓝 (graphLaw antidiagonal), Tendsto (fun n =>
      (uniformLaw (S n) (hS n) : Measure (Equiv.Perm (Fin (s n+1)))).real
        {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  apply random_square_antidiagonal s hs
  simpa only [integral_uniformLaw, ← Finset.sum_div, div_right_comm _ ((s _ + 1 : ℝ)^2)] using h

/-- Converts the first-moment asymptotic in the semilength m into the
normalization required by the weak-limit theorem at physical size 2m+1. -/
theorem odd_subquadratic {a : ℕ → ℝ} {c β : ℝ} (hβ : β < 2) (ha : ∀ m, 0 ≤ a m)
    (h : Tendsto (fun m => a m / (m:ℝ)^β) atTop (𝓝 c)) :
    Tendsto (fun m => a m / ((2*m : ℕ)+1 : ℝ)^2) atTop (𝓝 0) := by
  have hp : Tendsto (fun m : ℕ => (m:ℝ)^(-(2-β))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hβ) |>.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun m : ℕ => a m / (m:ℝ)^2) atTop (𝓝 0) := by
    have ht := h.mul hp
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [show -(2-β)=β-2 by ring, Real.rpow_sub hm', Real.rpow_two]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hm' β)]
  apply squeeze_zero' (Eventually.of_forall (fun m => div_nonneg (ha m) (sq_nonneg _))) _ h0
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  apply div_le_div_of_nonneg_left (ha m) (sq_pos_of_pos (by exact_mod_cast hm))
  push_cast
  nlinarith [show 0 ≤ (m:ℝ) by positivity, sq_nonneg (m:ℝ)]

/-- At odd sizes, the first-moment estimate at the exponent 7/4 already suffices. -/
theorem uniform_odd_diagonal_of_moment
    (S : (m : ℕ) → Finset (Equiv.Perm (Fin (2*m+1)))) (hS : ∀ m, (S m).Nonempty) {c : ℝ}
    (h : Tendsto (fun m => ((∑ p ∈ S m, (Concentration.inversionCount p : ℝ)) /
      (S m).card) / (m:ℝ)^(7/4:ℝ)) atTop (𝓝 c)) :
    ∀ V ∈ 𝓝 (graphLaw diagonal), Tendsto (fun m =>
      (uniformLaw (S m) (hS m) : Measure (Equiv.Perm (Fin (2*m+1)))).real
        {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  apply uniform_square_diagonal (fun m => 2*m) (tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id) S hS
  exact odd_subquadratic (by norm_num) (fun _ => by positivity) h

theorem uniform_odd_antidiagonal_of_moment
    (S : (m : ℕ) → Finset (Equiv.Perm (Fin (2*m+1)))) (hS : ∀ m, (S m).Nonempty) {c : ℝ}
    (h : Tendsto (fun m => ((∑ p ∈ S m, (Concentration.increasingCount p : ℝ)) /
      (S m).card) / (m:ℝ)^(7/4:ℝ)) atTop (𝓝 c)) :
    ∀ V ∈ 𝓝 (graphLaw antidiagonal), Tendsto (fun m =>
      (uniformLaw (S m) (hS m) : Measure (Equiv.Perm (Fin (2*m+1)))).real
        {p | squarePermuton p ∉ V}) atTop (𝓝 0) := by
  apply uniform_square_antidiagonal (fun m => 2*m)
    (tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id) S hS
  exact odd_subquadratic (by norm_num) (fun _ => by positivity) h

end Unique231.Empirical
