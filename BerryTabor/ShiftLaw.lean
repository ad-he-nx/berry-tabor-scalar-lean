module

public import BerryTabor.RareRegular
public import BerryTabor.ConcentrationTrial
public import BerryTabor.BorelMesh

@[expose] public section


/-!
# Uniformity over arbitrary lattice shifts

The shift is a separate mesh coordinate. It can change discontinuously
with h, and may be chosen after the draw. There is no continuity
assumption on a path of shifts.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

/-- Uniformity over a parameter is equivalent to convergence along all
sections, with no topological constraints on the sections. -/
theorem uniform_of_sections {I A : Type*} [Nonempty A] {l : Filter I}
    {f : I → A → ℝ} {a : ℝ} (h : ∀ s : I → A, Tendsto (fun i => f i (s i)) l (𝓝 a))
    {t : ℝ} (ht : 0 < t) : ∀ᶠ i in l, ∀ u, dist (f i u) a < t := by
  classical
  have he (i : I) : ∃ u, (dist (f i u) a < t → ∀ v, dist (f i v) a < t) := by
    by_cases hn : ∀ v, dist (f i v) a < t
    · exact ⟨Classical.arbitrary A, fun _ => hn⟩
    push Not at hn
    obtain ⟨u,hu⟩ := hn
    exact ⟨u,fun h => (hu.not_gt h).elim⟩
  choose s hs using he
  exact (Metric.tendsto_nhds.mp (h s) _ ht).mono hs

abbrev Shift (m : ℕ) := Fin m → unitInterval

def roundShift (d j : ℕ) {m : ℕ} (u : Shift m) : Shift m := fun i =>
  ⟨(unitMesh_covers d j (u i).property).choose,
   Ioc_subset_Icc_self (unitMesh_subset (unitMesh_covers d j (u i).property).choose_spec.1)⟩

lemma roundShift_error (d : ℕ) {m : ℕ} (u : Shift m) {h : ℝ} {j : ℕ}
    (hh : h ∈ dyadicBand j) (i : Fin m) :
    |(roundShift d j u i : ℝ) - u i| ≤ (2*h)^(d+2) := by
  have he := (unitMesh_covers d j (u i).property).choose_spec.2
  rw [abs_of_nonneg (sub_nonneg.mpr (show (u i : ℝ) ≤ roundShift d j u i from he.1))]
  exact he.2.trans (meshWidth_le d hh)

def unshift {m : ℕ} (u : Fin m → ℝ) : Shift m :=
  fun i => ⟨max 0 (min 1 (u i)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma unshift_coe {m : ℕ} (u : Shift m) : unshift (fun i => u i) = u := by
  ext i
  exact (congrArg (max (0:ℝ)) (min_eq_right (u i).property.2)).trans
    (max_eq_right (u i).property.1)


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m n d : ℕ} {a b : ℝ}

/-- The fixed-scale mesh event is uniform in all the rounded shifts. -/
theorem ae_shifted_deviation (E : ℝ → Shift m → Exposure μ)
    (hab : a < b) (p : Test) {k : ℕ} {C K : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hk : 2 ≤ k)
    (hsize : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, (E h u).Sizes (dyadicScale h) k C K (h^d)) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ → Shift m,
    Tendsto (fun h => (E (meshPoint d h) (roundShift d (dyadicScale h) (s h))).deviation
      (Band.physical hab) p ((meshPoint d h)^d) ω) (𝓝[>] 0) (𝓝 0) := by
  let X := fun (_ : ℕ) (x : ℝ × (Fin m → ℝ)) =>
    (E x.1 (unshift x.2)).deviation (Band.physical hab) p (x.1^d)
  have ht : MeshTail μ (shiftedMesh d m) X := by
    apply MeshTail.of_exposures hab p hC hK hk
    filter_upwards [eventually_shell d hsize] with j hj
    intro x hx
    have hh := (Finset.mem_product.mp hx).1
    have hz := shellMesh_subset hh
    have hs := hj x.1 hh (unshift x.2)
    rw [dyadicScale_eq hz] at hs
    exact ⟨_,x.1^d,pow_pos ((dyadic_pos _).trans hz.1) _,hs,.rfl⟩
  filter_upwards [ae_mesh_small (exponential_shiftedMesh d m) ht] with ω hω
  intro s
  refine Metric.tendsto_nhds.mpr fun t ht' => ?_
  filter_upwards [dyadicScale_tendsto.eventually (hω t ht'), meshPoint_eventually d] with h hh hp
  let u := roundShift d (dyadicScale h) (s h)
  have hu : (meshPoint d h, fun i => (u i : ℝ)) ∈ shiftedMesh d m (dyadicScale h) :=
    Finset.mem_product.mpr ⟨hp.1, Fintype.mem_piFinset.mpr fun i =>
      (unitMesh_covers d (dyadicScale h) (s h i).property).choose_spec.1⟩
  have he := hh _ hu
  simp only [X,unshift_coe] at he
  rw [Real.dist_eq, sub_zero]
  exact he


/-- For every h and shift the mesh model may omit core boundary strips.
Rounding is done on h and shift simultaneously. -/
def RoundsTo (d : ℕ) (X Y : ℝ → Shift m → Spectrum) : Prop :=
  ∃ (M K : ℝ), 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, ∃ c : Coupling (X h u)
      (Y (meshPoint d h) (roundShift d (dyadicScale h) u)),
      c.Close (K*h^(d+1)) ∧ (meshPoint d h)^d * c.defect ≤ η ∧
        (meshPoint d h)^d * c.size ≤ M

lemma RoundsTo.limit {X Y : ℝ → Shift m → Spectrum} (H : RoundsTo d X Y)
    (hab : a < b) (p : Test) (s : ℝ → Shift m) :
    Tendsto (fun h => modelAverage (Band.physical hab) p (X h (s h)) (h^d) -
      modelAverage (Band.physical hab) p
        (Y (meshPoint d h) (roundShift d (dyadicScale h) (s h))) ((meshPoint d h)^d))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,K,hM,he⟩ := H
  refine Metric.tendsto_nhds.mpr fun t ht => ?_
  obtain ⟨δ,hδ,hu⟩ := physical_average_uniform hab p hM (half_pos ht)
  have hk : Tendsto (fun h : ℝ => K*h) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_const.mul continuous_id' :
      Continuous (fun h : ℝ => K*h)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [he δ hδ, meshPoint_relative d hδ, hk.eventually (gt_mem_nhds hδ),
    self_mem_nhdsWithin] with h hh hr hx hpos
  change 0 < h at hpos
  change K*h < δ at hx
  obtain ⟨c,hc,hd,hn⟩ := hh (s h)
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt (hu _ _ c _ _ (pow_pos hpos d) hr.1 hr.2 _ hd hn) (half_lt_self ht)
  intro i
  apply (hc i).trans
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hx.le (pow_nonneg hpos.le d)]

end BerryTabor
