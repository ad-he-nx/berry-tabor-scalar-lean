module

public import BerryTabor.MatchingFrameLaw
public import BerryTabor.MatchingRetention
public import BerryTabor.RareAmbient
public import BerryTabor.RareExhaustion

@[expose] public section


/-!
# From rational cubes to a bounded action region

Open regions of fixed derivative sign are exhausted by rational cubes.
The projection of volume on the retained cubes is dominated by that of
the full action region. The comparison to the full shifted lattice is
an exact inclusion, with the missing mass computed by the two Weyl laws.
-/

noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff
open Rare.Box (Point core partial₀)

variable {n d : ℕ} {U A : Set (Point d)} {H : Point d → ℝ} {V : PhaseBand}

/-- Countably many simultaneous laws indexed independently of H. -/
def AllFrames (H : Point d → ℝ) : Prop :=
  ∀ (m : ℕ) (L : ℚ) (F : Fin m → Frame d), 0 < L →
    (∀ i, (F i).rational) →
    (Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) →
      Simultaneous (fun i => H ∘ (F i).chart L)

/-- The finite list of all physical lattice levels, including multiplicity. -/
def region (U : Set (Point d)) (H : Point d → ℝ) (u : ℝ → Point d) (h : ℝ) :=
  ambientSpectrum (ambient U h (u h)) h (u h) H

theorem region_weyl (H : Point d → ℝ) (hU : Bornology.IsBounded U)
    (hj : volume (frontier U) = 0) (u : ℝ → Point d) :
    Weyl d (region U H u) (volume.real U) := by
  apply (ambient_weyl hU hj u).congr'
  exact .of_forall fun h => by
    change _ = h^d * (Fintype.card ↥(ambient U h (u h)) : ℝ)
    rw [Fintype.card_coe]

theorem subregion_profile (hf : Measurable H) (hν : V.ν = (volume.restrict U).map H)
    (ha : A ⊆ U) {r : Profile}
    (hp : (volume.restrict A).map H =
      volume.withDensity fun x => ENNReal.ofReal (r.r x)) :
    V.Subvolume r ∧ r.volumeOn V.a V.b = volume.real A := by
  let μ := (volume.restrict A).map H
  have hle : μ ≤ V.ν := by
    rw [hν]
    apply Measure.le_iff.mpr
    intro s hs
    rw [show μ = (volume.restrict A).map H from rfl,Measure.map_apply hf hs,Measure.map_apply hf hs]
    exact (Measure.restrict_mono ha le_rfl) _
  have hev : ∀ᵐ x ∂μ, x ∈ Icc V.a V.b := ae_mono hle V.support
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ x in s ∩ Icc V.a V.b, r.r x) = μ.real s := by
    have hh : μ.real (s ∩ Icc V.a V.b) = μ.real s := by
      rw [← measureReal_restrict_apply hs, Measure.restrict_eq_self_of_ae_mem hev]
    rw [← hh,measureReal_def,show μ = _ from hp,withDensity_apply _ (hs.inter measurableSet_Icc),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall r.nonneg)
        r.measurable.aestronglyMeasurable]
  refine ⟨fun s hs => (he s hs).trans_le (ENNReal.toReal_mono (measure_ne_top V.ν s) (hle s)),?_⟩
  have hh := he univ MeasurableSet.univ
  rw [univ_inter,show μ = (volume.restrict A).map H from rfl,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ,measureReal_restrict_apply_univ] at hh
  exact hh

namespace Moving

/-- Rational laws on all finite families inside the permitted region.
The scale h used in the level here is the physical scale. -/
def OnFrames (W : Set (Point d)) (H : ℝ → Point d → ℝ) : Prop :=
  ∀ (m : ℕ) (L : ℚ) (F : Fin m → Frame d) (hL : 0 < L), (∀ i, (F i).rational) →
    (Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) →
    (∀ i, core (F i).lo L ⊆ W) →
    (∀ i, ∀ x ∈ core (F i).lo L, if (F i).rev then partial₀ (H 0) x < 0 else
      0 < partial₀ (H 0) x) → ∀ u : ℝ → Point d,
    RationalLaw d (fun h => actions F L (H h) h (u h))
      (actionsProfile F (H 0) (Rat.cast_pos.mpr hL))

theorem actions_weyl {m : ℕ} (H : ℝ → Point d → ℝ) (F : Fin m → Frame d)
    {L : ℝ} (hL : 0 < L) (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    (u : ℝ → Point d) :
    Weyl d (fun h => actions F L (H h) h (u h)) (volume.real (⋃ i, core (F i).lo L)) := by
  apply (Batch.actions_weyl F (H 0) hL hd u).congr'
  exact .of_forall fun _ => rfl

variable {W O : Set (Point (n+2))} {D : ℝ → Set (Point (n+2))}
    {P : ℝ → Point (n+2) → ℝ}

def levels (D : ℝ → Set (Point d)) (P : ℝ → Point d → ℝ) (u : ℝ → Point d) (h : ℝ) :=
  region (D h) (P h) u h

/-- Exhaust by compact subsets of O. All such subsets eventually remain
inside the moving readout domain, and O has full phase volume. -/
theorem transfer (hf : ContDiff ℝ ∞ (P 0)) (ho : IsOpen O) (hfin : volume O ≠ ⊤)
    (hne : ∀ᵐ x ∂volume.restrict O, partial₀ (P 0) x ≠ 0)
    (hs : OnFrames W P) (hw : O ⊆ W)
    (hν : V.ν = (volume.restrict O).map (P 0))
    (hD : ∀ᶠ h in 𝓝[>] (0:ℝ), Bornology.IsBounded (D h))
    (hin : ∀ A ⊆ O, IsCompact A → ∀ᶠ h in 𝓝[>] (0:ℝ), A ⊆ D h)
    (u : ℝ → Point (n+2)) (hY : Weyl (n+2) (levels D P u) (volume.real O)) :
    Tendsto (fun h => V.law (levels D P u h) (h^(n+2)))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have hm : V.mass = volume.real O := by
    rw [PhaseBand.mass,hν,map_measureReal_apply hf.continuous.measurable MeasurableSet.univ,
      preimage_univ,measureReal_restrict_apply_univ]
  apply V.law_of_retention (by omega) (by rw [hm]; exact hY)
  intro δ hδ
  have hg : Continuous (partial₀ (P 0)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨m,L,F,hL,hr,hi,hd,hp,hl⟩ := exhaust ho hfin hg hne hδ
  have hL' : 0 < (L : ℝ) := Rat.cast_pos.mpr hL
  have hc : (⋃ i, core (F i).lo L) ⊆ O := iUnion_subset hi
  have hcomp : IsCompact (⋃ i, core (F i).lo L) := isCompact_iUnion fun _ => isCompact_Icc
  have hs' := hs m L F hL hr hd (fun i => (hi i).trans hw) hp u
  have ht := actions_projection F hL' hf hd hp
  obtain ⟨hb,hv⟩ := subregion_profile hf.continuous.measurable hν hc ht
  refine ⟨_,_,hs',hb,?_,?_,?_⟩
  · rw [hv,hm,← measureReal_sdiff hc hcomp.measurableSet hfin]
    exact hl
  · rw [hv]
    exact actions_weyl P F hL' hd u
  · filter_upwards [self_mem_nhdsWithin,hD,hin _ hc hcomp] with h hh hh' ha
    exact ⟨retain F (P h) hL' hh hd (fun z hz => (mem_ambient hh' hh).mpr (ha hz))⟩

end Moving

theorem region_poisson {U : Set (Point (n+2))} {H : Point (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ H) (hU : Bornology.IsBounded U)
    (hj : volume (frontier U) = 0)
    (hne : ∀ᵐ x ∂volume.restrict U, partial₀ H x ≠ 0)
    (hs : AllFrames H) (hν : V.ν = (volume.restrict U).map H) (u : ℝ → Point (n+2)) :
    Tendsto (fun h => V.law (region U H u h) (h^(n+2)))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have he : interior U =ᵐ[volume] U := by
    have hu : ∀ᵐ x ∂volume, x ∉ frontier U := by simpa [ae_iff] using hj
    filter_upwards [hu] with x hx
    exact ⟨fun h => interior_subset h, fun h => by
      by_contra hn
      exact hx ⟨subset_closure h,hn⟩⟩
  have hfin : volume (interior U) ≠ ⊤ :=
    measure_ne_top_of_subset interior_subset hU.measure_lt_top.ne
  have hreg := ae_mono (Measure.restrict_mono (interior_subset (s := U)) le_rfl) hne
  have hfr : Moving.OnFrames U (fun _ => H) :=
    fun m L F hL hr hd _ hp v =>
      actions_rational F (Rat.cast_pos.mpr hL) hf hp (hs m L F hL hr hd) v
  apply Moving.transfer (P := fun _ => H) (D := fun _ => U) hf isOpen_interior hfin hreg hfr interior_subset
    (by rw [Measure.restrict_congr_set he]; exact hν) (.of_forall fun _ => hU)
    (fun _ ha _ => .of_forall fun _ => ha.trans interior_subset) u
  rw [measureReal_congr he]
  exact region_weyl H hU hj u

end BerryTabor.Batch
