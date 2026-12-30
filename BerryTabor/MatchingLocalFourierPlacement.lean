module

public import BerryTabor.MatchingLocalFourierPeriodic
public import BerryTabor.MatchingLocalFourierSmoothPacket
public import BerryTabor.MatchingLocalFourierChannelBound
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section


/-!
# Compactly supported packet representatives in the physical chart

A single Euclidean cell contains the supports of both amplitudes.
Multiplying the outgoing amplitude by a fixed smooth cutoff is exact
on the chart where its image in the Hilbert space is evaluated.
-/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instPlacementCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instPlacementProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace


open scoped _root_.Classical

variable {o : Point d} {u : E d → ℂ}

def chartVector (o : Point d) (u : E d → ℂ) : Vec d :=
  if h : Continuous (u ∘ rep o) then vector ⟨_,h⟩ else 0

theorem chartVector_eq {v : C(Angle d,ℂ)} (he : ∀ t, v t = u (rep o t)) :
    chartVector o u = vector v := by
  have he' : (⇑v) = u ∘ rep o := funext he
  rw [chartVector, dite_eq_left (show Continuous (u ∘ rep o) by rw [← he']; exact v.continuous)]
  congr 1
  exact ContinuousMap.ext fun t => (he t).symm

theorem patch_radius {K : Set (E d)} (hK : IsCompact K) (hi : K ⊆ interior (cell o)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y : E d, ‖y‖ < r → x+y ∈ cell o := by
  obtain ⟨r,hr,he⟩ := hK.exists_thickening_subset_open isOpen_interior hi
  refine ⟨r,hr,fun x hx y hy => interior_subset (he (Metric.mem_thickening_iff.mpr ⟨x,hx,?_⟩))⟩
  simpa only [dist_eq_norm,add_sub_cancel_left] using hy

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [IsLocallyFiniteMeasure ν]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ} {b : Left.Data d → ℂ}
    {K : Set (E d)}

def Footprint (a : Left.Params d Z → ℂ) := (fun p : Left.Params d Z => p.2.1) '' tsupport a

theorem placed (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hi : Footprint a ⊆ interior (cell o)) (h : ℝ) :
    ∃ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) ∧ Lift v (Left.packet ν φ a h) o ∧
      (∀ t, v t = Left.packet ν φ a h (rep o t)) ∧
      chartVector o (Left.packet ν φ a h) = vector v := by
  have hk : HasCompactSupport (Left.packet ν φ a h) :=
    (hc.image (continuous_fst.comp continuous_snd)).of_isClosed_subset (isClosed_tsupport _)
      (support_packet ν φ hc h)
  obtain ⟨v,hv,hl,he⟩ := periodize (smooth_packet ν hφ ha hc h) hk
    ((support_packet ν φ hc h).trans hi)
  exact ⟨v,hv,hl,he,chartVector_eq he⟩

theorem placed_cut (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hi : Footprint a ⊆ interior (cell o))
    (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project))
    (he : ∀ x ∈ Footprint a, f.val (torus x) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, ∃ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) ∧
      Lift (asComplex f hf * v) (Left.packet ν φ a h) o ∧ ‖v‖ ≤ B ∧
      chartVector o (Left.packet ν φ a h) = vector v := by
  obtain ⟨B,hB,hb⟩ := packet_control ν hφ ha hc
  refine ⟨B,hB,fun h => ?_⟩
  obtain ⟨v,hv,hl,hv',he'⟩ := placed ν hφ ha hc hi h
  refine ⟨v,hv,?_,(ContinuousMap.norm_le _ hB).mpr ?_,he'⟩
  · have hf' : asComplex f hf * v = v := by
      ext1 t
      change ((f.val t : ℝ) : ℂ) * v t = v t
      by_cases ht : v t = 0
      · rw [ht,mul_zero]
      have ht' : rep o t ∈ Footprint a :=
        support_packet ν φ hc h (subset_closure (show Left.packet ν φ a h (rep o t) ≠ 0 by
          rwa [← hv']))
      have he'' := he _ ht'
      rw [torus_rep] at he''
      rw [he'',Complex.ofReal_one,one_mul]
    rwa [hf']
  intro t
  rw [hv']
  exact (hb h).2.2 _

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem trim (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hK : IsCompact K) (hi : K ⊆ interior (cell o)) :
    ∃ c : Left.Params d Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      Footprint c ⊆ interior (cell o) ∧ ∀ h, ∀ x ∈ K, ∀ z, c (h,x,z) = a (h,x,z) := by
  obtain ⟨V,hV,hKV,hVU,_⟩ := exists_open_between_and_isCompact_closure hK isOpen_interior hi
  obtain ⟨β,hβ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hV hK.isClosed hKV
  let c (p : Left.Params d Z) := (β p.2.1 : ℂ) * a p
  have hm : ContDiff ℝ ∞ c :=
    (Complex.ofRealCLM.contDiff.comp (hβ.comp (contDiff_fst.comp contDiff_snd))).mul ha
  have hi' : tsupport c ⊆ (fun p : Left.Params d Z => p.2.1) ⁻¹' closure V := by
    refine closure_minimal ?_ (isClosed_closure.preimage (continuous_fst.comp continuous_snd))
    intro p hp
    apply subset_closure
    rw [← hs]
    exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hp)
  refine ⟨c,hm,hc.mul_left,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hVU (hi' hp)
  intro h x hx z
  simp only [c,(he x).mp hx,Complex.ofReal_one,one_mul]

end BerryTabor.Toroidal.FourierLocal
