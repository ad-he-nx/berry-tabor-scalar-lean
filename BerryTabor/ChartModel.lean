module

public import BerryTabor.Volume
public import BerryTabor.ProcessLaw
public import BerryTabor.MatchingCharts
public import BerryTabor.MatchingSites

@[expose] public section


/-!
# From a finite family of action charts to a band approximation

The finite family may change when the tolerance is reduced. In each
family the shifted lattice and the corrected energies are fixed before
taking the small-divisor threshold to zero.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

/-- A direct volume identity for the projected chart family and a
comparison with the projected volume of the whole physical band. -/
structure ChartModel (d : ℕ) (V : PhaseBand) (r : Profile) where
  E : Type
  [normed : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  dim : Module.finrank ℝ E = d
  L : Submodule ℤ E
  [discrete : DiscreteTopology L]
  [lattice : IsZLattice ℝ L]
  vol : Measure E
  [haar : vol.IsAddHaarMeasure]
  J : Type
  [fin : Fintype J]
  D : ℝ
  M : ℝ
  C : ℝ
  hD : 0 < D
  hM : 0 ≤ M
  hC : 0 ≤ C
  charts : Matching.Charts E J vol D M C
  θ : ℝ → J → E
  H : ℝ → J → E → ℝ
  interior : ∀ j, MapsTo (H 0 j) (charts.region j) (Ioo V.a V.b)
  projection : ∀ s : Set ℝ, MeasurableSet s →
    (∫ e in s ∩ Icc V.a V.b, r.r e) =
      ∑ j, vol.real (charts.region j ∩ H 0 j ⁻¹' s) / ZLattice.covolume L vol
  contained : ∀ s : Set ℝ, MeasurableSet s →
    (∑ j, vol.real (charts.region j ∩ H 0 j ⁻¹' s) / ZLattice.covolume L vol) ≤ V.ν.real s

attribute [instance] ChartModel.normed ChartModel.ip ChartModel.fd ChartModel.meas
  ChartModel.borel ChartModel.discrete ChartModel.lattice ChartModel.haar ChartModel.fin

namespace ChartModel
variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)

def grid := G.charts.spectrum G.L G.θ G.H

lemma count : Weyl d G.grid (r.volumeOn V.a V.b) := by
  have he := G.projection univ MeasurableSet.univ
  simp only [univ_inter, preimage_univ, inter_univ] at he
  have h := G.charts.weyl G.L G.θ G.H
  rw [G.dim] at h
  rw [Profile.volumeOn, he]
  exact h

include G in
lemma contained_volume : V.Subvolume r :=
  fun s hs => (G.projection s hs).trans_le (G.contained s hs)


/-- A smallness threshold depending on the frequency geometry and tolerance
alone. In particular it does not depend on the corrected symbol. -/
def threshold (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :=
  (Matching.normal_forms_give_sites G.L d G.dim hd G.J G.hD G.hM hε).choose

lemma threshold_pos (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) : 0 < G.threshold hd hε :=
  (Matching.normal_forms_give_sites G.L d G.dim hd G.J G.hD G.hM hε).choose_spec.1

/-- A single cutoff is sufficient. The index of the candidate grid may
include this cutoff, since the higher order energy corrections can depend on it. -/
def NormalForms (S : ℝ → SpectralBand) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) : Prop :=
  ∃ δ A B R : ℝ, 0 < δ ∧ δ < G.threshold hd hε ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h,
      Nonempty (Matching.NormalForm d (G.grid h) (S h)
        (G.charts.atlas G.L G.θ G.H h hh) δ A B R)

lemma sites {S : ℝ → SpectralBand} (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hN : G.NormalForms S hd hε)
    (hcover : V.mass - r.volumeOn V.a V.b ≤ ε) :
    Nonempty (SiteData d G.grid S V.mass ε) := by
  have hr := (Matching.normal_forms_give_sites G.L d G.dim hd G.J G.hD G.hM hε).choose_spec.2
  obtain ⟨δ,A,B,R,hδ,hsmall,hA,hB,hf⟩ := hN
  refine hr δ hδ hsmall (R := R) hA hB G.hC G.count hcover ?_
  filter_upwards [hf,self_mem_nhdsWithin] with h hh hpos
  exact ⟨_,hh hpos⟩

end ChartModel

namespace PhaseBand
variable (V : PhaseBand)

def origins : ProbabilityMeasure ℝ :=
  ⟨uniformBand V.offset (V.offset+V.mass),
    (Band.physical (lt_add_of_pos_right V.offset V.positive)).prob⟩

def law (s : Spectrum) (ε : ℝ) : ProbabilityMeasure Counting :=
  V.origins.map (Counting.translate s V.F ε)

def Conclusion (d : ℕ) (S : ℝ → SpectralBand) : Prop :=
  Tendsto (fun h => V.law (S h).read (h^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem conclusion_of_weak {d : ℕ} {S : ℝ → SpectralBand} (h : V.ν ≪ volume)
    (hw : WeakPoisson (V.cumulative h).band d (fun x => (S x).read)) :
    V.Conclusion d S := by
  have he : V.origins = (V.cumulative h).band.origins := by
    apply Subtype.ext
    change uniformBand V.offset (V.offset + V.mass) = uniformBand (V.F V.a) (V.F V.b)
    rw [V.bottom h, V.top]
  unfold Conclusion law
  rw [he]
  exact hw

end PhaseBand
end BerryTabor
