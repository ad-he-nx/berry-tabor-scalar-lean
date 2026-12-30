module

public import BerryTabor.MatchingChartProfile
public import BerryTabor.MovingSupported

@[expose] public section


/-!
# Local chart agreement and support of the profile

The physical symbols only need to agree on the sampled action regions
at zero and at sufficiently small positive h. No relation among shifts
in the distinct charts is needed.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (profile)
open Batch (Frame)

variable {d n m : ℕ} {V : PhaseBand} {r : Profile}

def Profile.onBand (r : Profile) (V : PhaseBand) : Profile where
  r := (Icc V.a V.b).indicator r.r
  measurable := r.measurable.indicator measurableSet_Icc
  nonneg := indicator_nonneg fun x _ => r.nonneg x
  bounded := by
    obtain ⟨K,hK⟩ := r.bounded
    refine ⟨K,fun x => ?_⟩
    by_cases h : x ∈ Icc V.a V.b
    · rw [indicator_of_mem h]; exact hK x
    · rw [indicator_of_notMem h]; exact (r.nonneg x).trans (hK x)

@[simp] theorem Profile.volumeOn_onBand :
    (r.onBand V).volumeOn V.a V.b = r.volumeOn V.a V.b := by
  simp only [Profile.volumeOn,Profile.onBand,setIntegral_indicator measurableSet_Icc,inter_self]

theorem RationalLaw.of_onBand {Y : ℝ → Spectrum} (h : RationalLaw d Y (r.onBand V))
    (hr : ∀ᵐ x, x ∉ Icc V.a V.b → r.r x = 0) : RationalLaw d Y r := by
  apply h.same_projection
  apply withDensity_congr_ae
  filter_upwards [hr] with x hx
  apply congrArg ENNReal.ofReal
  by_cases h : x ∈ Icc V.a V.b
  · exact indicator_of_mem h _
  · exact (indicator_of_notMem h _).trans (hx h).symm

/-- A canonical representative supported in the physical band. -/
def ChartModel.onBand (G : ChartModel d V r) : ChartModel d V (r.onBand V) :=
  { G with
    projection := fun s hs => by
      simp only [Profile.onBand,setIntegral_indicator measurableSet_Icc,inter_assoc,inter_self]
      exact G.projection s hs }

namespace ChartModel.BoxCoordinates

variable {G : ChartModel (n+2) V r} {F : Fin m → Frame (n+2)} {L : ℝ}
    (X : BoxCoordinates G F L)

theorem local_law {A : ℝ → Fin m → Point (n+2) → ℝ} (hL : 0 < L)
    (hs : Batch.Moving.Simultaneous A)
    (hf : ∀ k, ContDiff ℝ ∞ (A 0 k)) (hi : ∀ k, Cube.Increasing (A 0 k))
    (he₀ : ∀ k, EqOn (A 0 k) (X.normalized 0 k) (core 0 1))
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, EqOn (A (h/L) k) (X.normalized (h/L) k) (core 0 1)) :
    RationalLaw (n+2) G.grid (r.onBand V) :=
  (X.of_normalized hL (hs hi) he).same_projection (withDensity_congr_ae
    ((X.density_local hL he₀ hf hi).mono fun _ hh => congrArg ENNReal.ofReal hh))

theorem band_law (hL : 0 < L) (hs : Batch.Moving.Simultaneous X.normalized)
    (hf : ∀ k, ContDiff ℝ ∞ (X.normalized 0 k))
    (hi : ∀ k, Cube.Increasing (X.normalized 0 k)) :
    RationalLaw (n+2) G.onBand.grid (r.onBand V) :=
  X.local_law hL hs hf hi (fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ _ => rfl)

variable {P : ℝ → Point (n+2) → ℝ} {W : Set (Point (n+2))}

/-- Common physical symbol on the regions, arbitrary shifts in each chart. -/
theorem onDomain {q : ℚ} (X : BoxCoordinates G F (q:ℝ))
    (hL : 0 < q) (hs : Batch.Moving.On W P)
    (hr : ∀ k, (F k).rational)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo q) (core (F j).lo q))
    (hw : ∀ k, core (F k).lo q ⊆ W)
    (hf : ContDiff ℝ ∞ (P 0))
    (hi : ∀ k, ∀ x ∈ core (F k).lo q, if (F k).rev then partial₀ (P 0) x < 0
      else 0 < partial₀ (P 0) x)
    (he₀ : ∀ k, ∀ x ∈ G.charts.region (X.j k), G.H 0 (X.j k) x = P 0 (X.e x))
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, ∀ x ∈ G.charts.region (X.j k),
      G.H h (X.j k) x = P h (X.e x)) :
    RationalLaw (n+2) G.grid (r.onBand V) := by
  have hL' : (0 : ℝ) < q := Rat.cast_pos.mpr hL
  have ha (k) (x) (hx : x ∈ core 0 1) :
      X.e.symm ((F k).chart q x) ∈ G.charts.region (X.j k) := by
    rw [X.region,X.e.apply_symm_apply]
    exact (F k).chart_inside hL' hx
  apply X.local_law hL' (hs m q F hL hr hd hw)
  · intro k
    rw [Batch.Moving.normalized, zero_mul]
    exact hf.comp ((F k).chart_smooth q)
  · intro k
    rw [Batch.Moving.normalized, zero_mul]
    exact (F k).increasing hL' hf (hi k)
  · intro k x hx
    rw [Batch.Moving.normalized,normalized,zero_mul,he₀ k _ (ha k x hx),X.e.apply_symm_apply]
    rfl
  · filter_upwards [he] with h hh
    intro k x hx
    rw [Batch.Moving.normalized,normalized,div_mul_cancel₀ _ hL'.ne',
      hh k _ (ha k x hx),X.e.apply_symm_apply]
    rfl

end ChartModel.BoxCoordinates
end BerryTabor
