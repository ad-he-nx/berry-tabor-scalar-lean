module

public import BerryTabor.ScalarMomentum

@[expose] public section


/-! # Properness from local ellipticity over a compact configuration manifold -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)
open Function
variable {N : ℕ}


namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
open Toroidal.FourierLocal


namespace Elliptic
variable [CompactSpace M]
    {b : ℕ} [TopologicalSpace X] [ChartedSpace (Space b) X]

omit [CompactSpace M] in
theorem local_compact (hq : C.Elliptic f) (h : P.Smooth b) (W : ChartWindow P) (t : ℝ) :
    ∃ K : Set X, IsCompact K ∧
      ∀ z, P.project z ∈ W.baseSet → f z ≤ t → z ∈ K := by
  obtain ⟨B,hB⟩ := hq.momentum W t
  let L := tsupport W.ρ.val ×ˢ Metric.closedBall (0:E d) B
  have hc : IsCompact L := W.ρ.compact.prod (isCompact_closedBall _ _)
  have hs : L ⊆ P.product W.i := fun _ h' => ⟨W.outer (W.inner h'.1),mem_univ _⟩
  refine ⟨P.physical W.i '' L,hc.image_of_continuousOn ((h.back _).continuousOn.mono hs),?_⟩
  rintro z ⟨hi,hz⟩ ht
  have he := P.inverse W.i z hi
  refine ⟨P.read W.i z,⟨hz,?_⟩,he⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hB _ hz (P.momentum W.i z) (by rwa [he])

theorem proper (hq : C.Elliptic f) (h : P.Smooth b) (hf : Continuous f) (t : ℝ) :
    IsCompact (f ⁻¹' Iic t) := by
  choose D hD using ChartWindow.around P
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (D x).baseSet)
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hD x⟩)
  choose K hK hS using fun x => hq.local_compact h (D x) t
  refine (s.finite_toSet.isCompact_biUnion (fun x _ => hK x)).of_isClosed_subset
    (isClosed_Iic.preimage hf) ?_
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_iUnion₂.mp (hc (mem_univ (P.project z)))
  exact mem_iUnion₂.mpr ⟨x,hx,hS x z (interior_subset he) hz⟩

end Elliptic
end Coefficients
end BerryTabor.Canonical.Unity
