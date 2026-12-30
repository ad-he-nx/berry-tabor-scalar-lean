module

public import BerryTabor.ConcentrationAffine

@[expose] public section


/-!
# Compactly supported law on smooth perturbations

These formulas identify the constructed series with the polynomial and
affine terms. The infinite draw is independent of h. The chart weights
are strictly positive and the image has compact closure in the smooth topology.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Chart

variable (C : Chart d E)

def affine (q : Cell d) (v : CoeffVector d) (x : E) : ℝ :=
  (v (.inl none) : ℝ) + ∑ i, (v (.inl (some i)) : ℝ) * (C.coord i x - q.center i)

def quadratic (v : CoeffVector d) (x : E) : ℝ :=
  ((v (.inl none) : ℝ) + ∑ i, (v (.inl (some i)) : ℝ) * C.coord i x) +
    ∑ p : Fin d × Fin d, (v (.inr p) : ℝ) * (C.coord p.1 x * C.coord p.2 x)

theorem term_positive {q : Cell d} (hj : 2 ≤ q.1) (v : CoeffVector d) (x : E) :
    C.term q v x = amplitude q.1 * (C.cutoff q x * C.affine q v x) := by
  have h0 : q.1 ≠ 0 := by omega
  have h1 : q.1 ≠ 1 := by omega
  simp only [term, Pi.smul_apply, smul_eq_mul, basis, ite_eq_right h0, ite_eq_right h1,
    Fintype.sum_sum_type, Fintype.sum_option, fine, mul_zero, mul_one, Finset.sum_const_zero,
    add_zero, affine, mul_add, Finset.mul_sum]
  congr 2
  · ring
  · funext i; ring

theorem term_initial {q : Cell d} (hj : q.1 = 0) (v : CoeffVector d) (x : E) :
    C.term q v x = C.ψ x * C.quadratic v x := by
  simp only [term, Pi.smul_apply, smul_eq_mul, basis, ite_eq_left hj,
    Fintype.sum_sum_type, Fintype.sum_option, coarse, mul_one, quadratic, mul_add, Finset.mul_sum]
  rw [hj,amplitude]
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]
  congr 1
  · congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

lemma term_off {q : Cell d} (v : CoeffVector d) {x : E} (h : C.ψ x = 0) :
    C.term q v x = 0 := by
  by_cases h0 : q.1 = 0
  · rw [C.term_initial h0, h, zero_mul]
  by_cases h1 : q.1 = 1
  · simp [term,basis,h1]
  · rw [C.term_positive (by omega),cutoff,h,zero_mul,zero_mul,mul_zero]

end Chart

/-- Countably many action charts, with compact extensions in ambient space. -/
abbrev Atlas (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℕ → Chart d E

namespace Atlas

variable (A : Atlas d E) (N : ℕ) {ε : ℝ} (hε : 0 < ε)

def family : ∀ _ : ℕ, Series (fun _ : Cell d => CoeffVector d) E := fun n => (A n).series

def weight (ε : ℝ) (n : ℕ) : ℝ := Series.chartScale (U := fun _ _ => CoeffVector d) A.family N ε n

include hε in
theorem weight_pos (n : ℕ) : 0 < A.weight N ε n :=
  Series.chartScale_pos (U := fun _ _ => CoeffVector d) A.family N hε n

def series : Series (fun _ : Index d => CoeffVector d) E :=
  Series.diagonal (U := fun _ _ => CoeffVector d) A.family N hε

theorem term_eq (p : Index d) (v : CoeffVector d) (x : E) :
    (A.series N hε).term p v x = A.weight N ε p.1 * (A p.1).term p.2 v x := rfl

theorem core {p : Index d} (hp : 2 ≤ p.2.1) (v : CoeffVector d) {x : E}
    (hx : (A p.1).Core p.2 x) :
    (A.series N hε).term p v =ᶠ[𝓝 x]
      fun y => A.weight N ε p.1 * amplitude p.2.1 * (A p.1).affine p.2 v y := by
  filter_upwards [hx.one] with y hy
  rw [term_eq,Chart.term_positive _ hp,hy,one_mul,mul_assoc]

theorem outside {p : Index d} (hp : 2 ≤ p.2.1) (v : CoeffVector d) {x : E}
    (hx : ¬ (A p.1).Inside p.2 x) : (A.series N hε).term p v =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [Chart.outside hx] with y hy
  rw [term_eq,Chart.term_positive _ hp,hy,zero_mul,mul_zero,mul_zero]

theorem vanishes {W : Set E} (hs : ∀ n x, x ∉ W → (A n).ψ x = 0)
    (ξ : Draw d) {x : E} (hx : x ∉ W) : ((A.series N hε).realization ξ).val x = 0 := by
  refine (A.series N hε).vanishes_off (fun i u y hy => ?_) ξ hx
  rw [term_eq,Chart.term_off _ _ (hs _ _ hy),mul_zero]

theorem small (ξ : Draw d) {k : ℕ} (hk : k ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ k ((A.series N hε).realization ξ).val x‖ < ε :=
  Series.diagonal_small (U := fun _ _ => CoeffVector d) A.family N hε ξ hk x

/-- Probability on smooth functions obtained from the full product law. -/
def law : Measure (Variation E) := (draws d).map (A.series N hε).realization

instance : IsProbabilityMeasure (A.law N hε) := by
  unfold law
  exact (Measure.isProbabilityMeasure_map_iff
    (A.series N hε).continuous_realization.measurable.aemeasurable).mpr (by infer_instance)

theorem compact : ∃ K : Set (Variation E), IsCompact K ∧ A.law N hε K = 1 :=
  (A.series N hε).distribution_compact (fun _ => vectorLaw d)

end Atlas
end BerryTabor.Probe
