module

public import BerryTabor.ActionVolume
public import BerryTabor.MatchingUnitReadout

@[expose] public section


/-!
# Countable action partitions and absolute unfolding on a phase space

Start from an actual Hamiltonian and a measure on the phase space. A
measurable partition modulo a null set suffices. The pushforward through
each action map may be supplied directly, or deduced from product
coordinates with a probability measure in the angle variable.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor
open Rare.Box (Point partial₀)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
    {d : ℕ} {O : ℕ → Set (Point d)} {f : ℕ → Point d → ℝ}
    {H : X → ℝ} {a b : ℝ}

/-- The coordinates can be extended by any measurable values off their
respective charts. Only the laws on the chart domains enter the proof. -/
structure ActionPartition (μ : Measure X) (W : Set X) (O : ℕ → Set (Point d)) where
  U : ℕ → Set X
  π : ℕ → X → Point d
  measurableSet : ∀ j, MeasurableSet (U j)
  disjoint : Pairwise (fun i j => Disjoint (U i) (U j))
  cover : (⋃ j, U j) =ᵐ[μ] W
  measurable : ∀ j, Measurable (π j)
  projection : ∀ j, (μ.restrict (U j)).map (π j) = volume.restrict (O j)

namespace ActionPartition

variable {T : Type*} [MeasurableSpace T] {U : ℕ → Set X}

open scoped Classical in
def first {A : Set X} {B : Set (Point d)} (e : A ≃ᵐ (B × T)) (x : X) : Point d :=
  if hx : x ∈ A then (e ⟨x,hx⟩).1.val else 0

lemma first_apply {A : Set X} {B : Set (Point d)} (e : A ≃ᵐ (B × T)) (x : A) :
    first e x.val = (e x).1.val := by simp [first,x.property]

lemma first_measurable {A : Set X} {B : Set (Point d)} (e : A ≃ᵐ (B × T))
    (hA : MeasurableSet A) : Measurable (first e) := by
  classical
  exact Measurable.dite (measurable_subtype_coe.comp (measurable_fst.comp e.measurable))
    measurable_const hA

lemma first_projection {A : Set X} {B : Set (Point d)} (e : A ≃ᵐ (B × T))
    (ν : Measure T) [IsProbabilityMeasure ν] (hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : MeasurePreserving e (μ.comap Subtype.val) ((volume.comap Subtype.val).prod ν)) :
    (μ.restrict A).map (first e) = volume.restrict B := by
  have hh : first e ∘ (Subtype.val : A → X) =
      (Subtype.val : B → Point d) ∘ (Prod.fst ∘ e) := funext (first_apply e)
  rw [← map_comap_subtype_coe hA μ, Measure.map_map (first_measurable e hA) measurable_subtype_coe,
    hh, ← Measure.map_map measurable_subtype_coe (measurable_fst.comp e.measurable),
    ← Measure.map_map measurable_fst e.measurable, he.map_eq, Measure.map_fst_prod,
    measure_univ, one_smul, map_comap_subtype_coe hB]

/-- Product coordinates with a probability angle law supply the needed
action-volume projection, including the normalization. -/
def ofProduct (ν : Measure T) [IsProbabilityMeasure ν]
    (e : ∀ j, U j ≃ᵐ (O j × T))
    (hu : ∀ j, MeasurableSet (U j)) (ho : ∀ j, MeasurableSet (O j))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hc : (⋃ j, U j) =ᵐ[μ] W)
    (he : ∀ j, MeasurePreserving (e j) (μ.comap Subtype.val) ((volume.comap Subtype.val).prod ν)) :
    ActionPartition μ W O where
  U := U
  π j := first (e j)
  measurableSet := hu
  disjoint := hd
  cover := hc
  measurable j := first_measurable (e j) (hu j)
  projection j := first_projection (e j) ν (hu j) (ho j) (he j)

lemma push (A : ActionPartition μ W O) (hH : Measurable H)
    (hf : ∀ j, Measurable (f j)) (he : ∀ j, ∀ x ∈ A.U j, H x = f j (A.π j x))
    {s : Set ℝ} (hs : MeasurableSet s) (hw : H ⁻¹' s ⊆ W) :
    μ (H ⁻¹' s) = ∑' j, volume (O j ∩ f j ⁻¹' s) := by
  have hcov : (⋃ j, A.U j ∩ H ⁻¹' s) =ᵐ[μ] H ⁻¹' s := by
    rw [← iUnion_inter]
    exact (A.cover.inter EventuallyEqSet.rfl).trans (EventuallyEqSet.of_eq (inter_eq_self_of_subset_right hw))
  rw [← measure_congr hcov, measure_iUnion
    (fun _ _ h => (A.disjoint h).mono inter_subset_left inter_subset_left)
    (fun j => (A.measurableSet j).inter (hH hs))]
  apply tsum_congr
  intro j
  have heq : A.U j ∩ H ⁻¹' s = (A.π j ⁻¹' (f j ⁻¹' s)) ∩ A.U j := by
    ext x
    simp only [mem_inter_iff,mem_preimage]
    exact ⟨fun h => ⟨(he j x h.1) ▸ h.2,h.1⟩,fun h => ⟨h.2,(he j x h.2).symm ▸ h.1⟩⟩
  rw [heq, ← Measure.restrict_apply ((A.measurable j) (hf j hs)),
    ← Measure.map_apply (A.measurable j) (hf j hs), A.projection,
    Measure.restrict_apply (hf j hs), inter_comm]

end ActionPartition

/-- Finiteness of the window and of the volume strictly below it are
independent of how the action coordinates are chosen. -/
structure PhaseWindow (μ : Measure X) (H : X → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable H
  ab : a ≤ b
  finite : μ (H ⁻¹' Icc a b) ≠ ⊤
  positive : 0 < μ.real (H ⁻¹' Icc a b)
  below : μ (H ⁻¹' Iio a) ≠ ⊤

namespace PhaseWindow
variable (V : PhaseWindow μ H a b)

def band : PhaseBand where
  a := a
  b := b
  ab := V.ab
  offset := μ.real (H ⁻¹' Iio a)
  ν := (μ.restrict (H ⁻¹' Icc a b)).map H
  finite := by
    have : IsFiniteMeasure (μ.restrict (H ⁻¹' Icc a b)) :=
      isFiniteMeasure_restrict.mpr V.finite
    infer_instance
  positive := by
    rw [map_measureReal_apply V.measurable MeasurableSet.univ,preimage_univ,
      measureReal_restrict_apply_univ]
    exact V.positive
  support := by
    apply (ae_map_iff V.measurable.aemeasurable (p := fun x => x ∈ Icc a b)
      measurableSet_Icc).mpr
    exact ae_restrict_mem (V.measurable measurableSet_Icc)

lemma volume_eq {s : Set ℝ} (hs : MeasurableSet s) :
    V.band.ν s = μ (H ⁻¹' (s ∩ Icc a b)) := by
  change ((μ.restrict (H ⁻¹' Icc a b)).map H) s = _
  rw [Measure.map_apply V.measurable hs,Measure.restrict_apply (V.measurable hs),preimage_inter]

lemma mass : V.band.mass = μ.real (H ⁻¹' Icc a b) := by
  rw [PhaseBand.mass,measureReal_def,V.volume_eq MeasurableSet.univ,univ_inter]
  rfl

theorem projects (A : ActionPartition μ W O) (hw : H ⁻¹' Icc a b ⊆ W)
    (hf : ∀ j, Measurable (f j)) (he : ∀ j, ∀ x ∈ A.U j, H x = f j (A.π j x)) :
    V.band.Projects O f := by
  intro s hs
  rw [V.volume_eq hs]
  exact A.push V.measurable hf he (hs.inter measurableSet_Icc)
    ((preimage_mono inter_subset_right).trans hw)

end PhaseWindow

lemma PhaseBand.Projects.ac {V : PhaseBand} [NeZero d] (h : V.Projects O f)
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0) : V.ν ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  rw [h s hs, ENNReal.tsum_eq_zero]
  intro j
  have hm := (hf j).continuous.measurable
  rw [inter_comm,← Measure.restrict_apply (hm (hs.inter measurableSet_Icc)),
    ← Measure.map_apply hm (hs.inter measurableSet_Icc)]
  exact Batch.projection_ac_of_restrict (hf j) (hne j) (measure_mono_null inter_subset_left hn)


/-- The actual cumulative phase volume, without a chart cutoff. -/
def phaseSublevel (μ : Measure X) (H : X → ℝ) (x : ℝ) := μ.real (H ⁻¹' Iic x)

namespace PhaseWindow
variable (V : PhaseWindow μ H a b)

theorem sublevel_eq {x : ℝ} (hx : x ∈ Icc a b) :
    phaseSublevel μ H x = V.band.F x := by
  have he : H ⁻¹' Iic x = (H ⁻¹' Iio a) ∪ (H ⁻¹' (Iic x ∩ Icc a b)) := by
    ext y
    simp only [mem_preimage,mem_Iic,mem_union,mem_Iio,mem_inter_iff,mem_Icc]
    exact ⟨fun h => (lt_or_ge (H y) a).imp_right fun ha => ⟨h,ha,h.trans hx.2⟩,
      fun h => h.elim (fun h' => h'.le.trans hx.1) And.left⟩
  have hd : Disjoint (H ⁻¹' Iio a) (H ⁻¹' (Iic x ∩ Icc a b)) :=
    disjoint_left.mpr fun _ hy hz => (not_lt_of_ge hz.2.1) hy
  rw [phaseSublevel,he,measureReal_union hd
    (V.measurable (measurableSet_Iic.inter measurableSet_Icc)) V.below
      (measure_ne_top_of_subset (preimage_mono inter_subset_right) V.finite)]
  change _ = _ + (V.band.ν (Iic x)).toReal
  rw [V.volume_eq measurableSet_Iic]
  rfl

theorem sublevel_top : phaseSublevel μ H b = V.band.offset + V.band.mass :=
  (V.sublevel_eq (right_mem_Icc.mpr V.ab)).trans V.band.top

theorem sublevel_bottom (hν : V.band.ν ≪ volume) : phaseSublevel μ H a = V.band.offset :=
  (V.sublevel_eq (left_mem_Icc.mpr V.ab)).trans (V.band.bottom hν)

theorem sublevel_lt (hν : V.band.ν ≪ volume) :
    phaseSublevel μ H a < phaseSublevel μ H b := by
  rw [V.sublevel_bottom hν,V.sublevel_top]
  exact lt_add_of_pos_right _ V.band.positive

/-- Uniform origins on the interval of cumulative physical volumes and
all observed eigenvalues counted with multiplicity. -/
def absoluteLaw (hν : V.band.ν ≪ volume) (Y : Spectrum) (ε : ℝ) : ProbabilityMeasure Counting :=
  ProbabilityMeasure.map (⟨uniformBand (phaseSublevel μ H a) (phaseSublevel μ H b),
    (Band.physical (V.sublevel_lt hν)).prob⟩ : ProbabilityMeasure ℝ)
      (Counting.translate Y (phaseSublevel μ H) ε)

lemma absoluteLaw_eq (hν : V.band.ν ≪ volume) {Y : Spectrum}
    (hi : ∀ i, Y.level i ∈ Icc a b) (ε : ℝ) :
    V.absoluteLaw hν Y ε = V.band.law Y ε := by
  have hor : (⟨uniformBand (phaseSublevel μ H a) (phaseSublevel μ H b),
      (Band.physical (V.sublevel_lt hν)).prob⟩ : ProbabilityMeasure ℝ) = V.band.origins := by
    apply Subtype.ext
    change uniformBand (phaseSublevel μ H a) (phaseSublevel μ H b) =
      uniformBand V.band.offset (V.band.offset + V.band.mass)
    rw [V.sublevel_bottom hν,V.sublevel_top]
  have he : Counting.translate Y (phaseSublevel μ H) ε = Counting.translate Y V.band.F ε := by
    funext y
    have hh : (fun i => (phaseSublevel μ H (Y.level i) - y) / ε) =
        fun i => (V.band.F (Y.level i) - y) / ε := by
      funext i
      rw [V.sublevel_eq (hi i)]
    unfold Counting.translate
    congr 1
  unfold absoluteLaw PhaseBand.law
  rw [hor,he]

theorem absolute_poisson (hν : V.band.ν ≪ volume) {S : ℝ → SpectralBand}
    (hS : ∀ᶠ h in 𝓝[>] (0:ℝ), (S h).J = Icc a b) (hc : V.band.Conclusion d S) :
    Tendsto (fun h => V.absoluteLaw hν (S h).read (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  apply hc.congr'
  filter_upwards [hS] with h hh
  exact (V.absoluteLaw_eq hν (fun i => hh ▸ ((S h).mem _).mp i.property) _).symm

/-- The resulting process is invariant under every reenumeration with
the same true eigenvalue multiplicities. -/
theorem absolute_poisson_of_multiplicity (hν : V.band.ν ≪ volume) {S : ℝ → SpectralBand}
    (hS : ∀ᶠ h in 𝓝[>] (0:ℝ), (S h).J = Icc a b) (hc : V.band.Conclusion d S)
    {Y : ℝ → Spectrum} (hy : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
      (S h).read.multiplicity r = (Y h).multiplicity r) :
    Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  apply (V.absolute_poisson hν hS hc).congr'
  filter_upwards [hy] with h hh
  simp only [absoluteLaw,Counting.translate_eq hh]

end PhaseWindow
end BerryTabor
