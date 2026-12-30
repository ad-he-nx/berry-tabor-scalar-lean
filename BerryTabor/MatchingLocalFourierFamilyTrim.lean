module

public import BerryTabor.MatchingLocalFourierFamily

@[expose] public section


/-! # Uniform lifts and support-preserving trimming for the family version -/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instFamilyTrimCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instFamilyTrimProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι : Type} {ν : ι → Measure Z}
    [∀ i, IsLocallyFiniteMeasure (ν i)]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ} {b : Left.Data d → ℂ}
    {K : Set (E d)}

theorem Family.placed_cut (S : Family ν) (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {o : Point d} (hi : Footprint a ⊆ interior (cell o))
    (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project))
    (he : ∀ x ∈ Footprint a, f.val (torus x) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ h : ℝ, ∃ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) ∧
      Lift (asComplex f hf * v) (Left.packet (ν i) φ a h) o ∧ ‖v‖ ≤ B ∧
      chartVector o (Left.packet (ν i) φ a h) = vector v := by
  obtain ⟨B,hB,hb⟩ := S.bound hc ha φ
  refine ⟨B,hB,fun i h => ?_⟩
  obtain ⟨v,hv,hl,hv',he'⟩ := placed (ν i) hφ ha hc hi h
  refine ⟨v,hv,?_,(ContinuousMap.norm_le _ hB).mpr ?_,he'⟩
  · have hf' : asComplex f hf * v = v := by
      ext1 t
      change ((f.val t : ℝ) : ℂ) * v t = v t
      by_cases ht : v t = 0
      · rw [ht,mul_zero]
      have ht' : rep o t ∈ Footprint a :=
        support_packet (ν i) φ hc h (subset_closure (show Left.packet (ν i) φ a h (rep o t) ≠ 0 by
          rwa [← hv']))
      have he'' := he _ ht'
      rw [torus_rep] at he''
      rw [he'',Complex.ofReal_one,one_mul]
    rwa [hf']
  intro t
  rw [hv']
  exact hb i h _

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem trim_support (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {o : Point d} (hK : IsCompact K) (hi : K ⊆ interior (cell o)) :
    ∃ c : Left.Params d Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      Footprint c ⊆ interior (cell o) ∧ (∀ p, a p = 0 → c p = 0) ∧
      ∀ h, ∀ x ∈ K, ∀ z, c (h,x,z) = a (h,x,z) := by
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
  refine ⟨c,hm,hc.mul_left,?_,fun p hp => by simp [c,hp],?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hVU (hi' hp)
  intro h x hx z
  simp only [c,(he x).mp hx,Complex.ofReal_one,one_mul]

end BerryTabor.Toroidal.FourierLocal
