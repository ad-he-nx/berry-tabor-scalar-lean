module

public import BerryTabor.MatchingChartLabels
public import BerryTabor.MovingPhysical
public import BerryTabor.MatchingRegion

@[expose] public section


/-!
# Transporting box laws to a chart grid

The normalized finite-box law controls all paths through the product
of the shift cubes. The paths used below come from the h-dependent
chart shifts and the integral coordinate change.
-/

noncomputable section

namespace BerryTabor.ChartModel.BoxCoordinates

open MeasureTheory Set Filter Topology
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (point mem_all profile)
open Batch (Frame)

variable {d m : ℕ} {V : PhaseBand} {r : Profile} {G : ChartModel d V r}
    {F : Fin m → Frame d} {L : ℝ} (X : BoxCoordinates G F L)

def density (hL : 0 < L) :=
  (Batch.density (fun k => profile (X.normalized 0 k))).rescale (L^d) (pow_nonneg hL.le d)

theorem of_normalized {ρ : Profile} {A : ℝ → Fin m → Point d → ℝ} (hL : 0 < L)
    (hs : ∀ s : ℝ → Shift (m*d),
      RationalLaw d (fun t => Batch.Moving.grid A t (s t)) ρ)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, EqOn (A (h/L) k) (X.normalized (h/L) k) (core 0 1)) :
    RationalLaw d G.grid (ρ.rescale (L^d) (pow_nonneg hL.le d)) := by
  have hh := (hs (fun t => X.shifts (t*L))).rescale hL
  simp only [div_mul_cancel₀ _ hL.ne'] at hh
  apply X.reindex hL
  apply hh.reindex
  filter_upwards [he] with h hh
  refine ⟨Equiv.refl _,fun i => ?_⟩
  exact hh i.1 (mem_all.mp i.2.property)

theorem law (hL : 0 < L)
    (hs : Batch.Moving.Simultaneous X.normalized)
    (hi : ∀ k, Cube.Increasing (X.normalized 0 k)) :
    RationalLaw d G.grid (X.density hL) :=
  X.of_normalized hL (hs hi) (Eventually.of_forall fun _ _ _ _ => rfl)

theorem rational (hL : 0 < L)
    (hs : Batch.Moving.Simultaneous X.normalized)
    (hi : ∀ k, Cube.Increasing (X.normalized 0 k))
    (hp : (X.density hL).r =ᵐ[volume] r.r) : RationalLaw d G.grid r :=
  (X.law hL hs hi).same_projection (withDensity_congr_ae
    (hp.mono fun _ he => congrArg ENNReal.ofReal he))

theorem from_actions {P : ℝ → Point d → ℝ} {u : ℝ → Point d} {ρ : Profile}
    (hL : 0 < L) (hs : RationalLaw d (fun h => Batch.actions F L (P h) h (u h)) ρ)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, X.e (G.θ h (X.j k)) = u h)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, ∀ x ∈ G.charts.region (X.j k),
      G.H h (X.j k) x = P h (X.e x)) :
    RationalLaw d G.grid ρ := by
  apply X.reindex hL
  apply hs.reindex
  filter_upwards [ht,he] with h ht he
  have hu : X.shifts h = Batch.twists F L h (u h) := by
    funext a
    simp only [shifts,twist,ht,Batch.twists]
  unfold boxes
  rw [hu]
  refine ⟨Equiv.refl _,fun i => ?_⟩
  let k := i.1
  let a := point (h/L) (Batch.shift (Batch.twists F L h (u h)) k) i.2.val
  change P h ((F k).chart L a) = X.normalized (h/L) k a
  have ha : X.e.symm ((F k).chart L a) ∈ G.charts.region (X.j k) := by
    rw [X.region,X.e.apply_symm_apply]
    exact (F k).chart_inside hL (mem_all.mp i.2.property)
  rw [normalized,div_mul_cancel₀ _ hL.ne',he k _ ha,X.e.apply_symm_apply]

theorem onFrames {q : ℚ} (X : BoxCoordinates G F (q:ℝ))
    {P : ℝ → Point d → ℝ} {u : ℝ → Point d} {W : Set (Point d)}
    (hL : 0 < q) (hs : Batch.Moving.OnFrames W P)
    (hr : ∀ k, (F k).rational)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo q) (core (F j).lo q))
    (hw : ∀ k, core (F k).lo q ⊆ W)
    (hi : ∀ k, ∀ x ∈ core (F k).lo q, if (F k).rev then partial₀ (P 0) x < 0
      else 0 < partial₀ (P 0) x)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, X.e (G.θ h (X.j k)) = u h)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, ∀ x ∈ G.charts.region (X.j k),
      G.H h (X.j k) x = P h (X.e x))
    (hp : (Batch.actionsProfile F (P 0) (Rat.cast_pos.mpr hL)).r =ᵐ[volume] r.r) :
    RationalLaw d G.grid r :=
  (X.from_actions (Rat.cast_pos.mpr hL) (hs m q F hL hr hd hw hi u) ht he).same_projection
    (withDensity_congr_ae (hp.mono fun _ hh => congrArg ENNReal.ofReal hh))

end BerryTabor.ChartModel.BoxCoordinates
