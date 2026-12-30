module

public import BerryTabor.ConcentrationPotential

@[expose] public section


/-!
# An explicit spectral example on the entire flat torus

Choose any smooth real potential V before choosing H. For prevalent H
of positive elliptic order the maximal-domain operator H(hD) + hV has
Poisson local statistics on every admissible window. All shifted
Fourier multipliers and all positive-length origin subintervals are
included.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Potential

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff ENNReal ComplexConjugate Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


open Matching (TorusSpace)

variable {d n : ℕ}

variable (V : C(Angle d, ℝ)) (hV : ContDiff ℝ ∞ (V ∘ project))

def rule (hV : ContDiff ℝ ∞ (V ∘ project)) : Prescription d 0 where
  lowerOrder i _ t := if i=1 then V t else 0
  smooth i := by
    by_cases hi : i = 1
    · simp [hi]
      exact hV.comp contDiff_snd
    simp only [hi,ite_false]
    exact contDiff_const

theorem rule_bounds (i N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖iteratedFDeriv ℝ N
      ((rule V hV).lowerOrder i (0 : Input d 0) ∘ project) y‖ ≤ B := by
  let f (_ : Point 0) := (rule V hV).lowerOrder i 0
  have hf : Regular f := by
    refine ⟨?_,⟨univ,isCompact_univ,fun x hx => False.elim (hx (mem_univ _))⟩⟩
    exact ((rule V hV).smooth i).comp (contDiff_const.prodMk contDiff_snd)
  obtain ⟨B,hB,hb⟩ := hf.angular_bound N
  exact ⟨B,hB,hb 0⟩

theorem estimates (H : Batch.FunctionSpace d) {m : ℝ} (hm : 0 < m) :
    (rule V hV).Estimates H m := by
  intro i N
  obtain ⟨B,hB,hb⟩ := rule_bounds V hV i N
  exact ⟨B,hB,fun x y => (hb y).trans
    (le_mul_of_one_le_right hB (growthRate_one hm _))⟩

theorem expansion (H : Batch.FunctionSpace d) (m : ℝ) :
    (rule V hV).Expansion H m (amplitude V) := by
  refine ⟨0,Eventually.of_forall fun h => ?_,?_,?_⟩
  · funext x t
    have hh : 1 ∈ Finset.Ico 1 (order d) := Finset.mem_Ico.mpr
      ⟨le_rfl,by unfold order; omega⟩
    simp [Prescription.amplitude,amplitude,Prescription.eval,rule,hh]
  · exact Eventually.of_forall fun _ _ => contDiff_const
  intro N
  refine ⟨0,le_rfl,Eventually.of_forall fun _ x y => ?_⟩
  change ‖iteratedFDeriv ℝ N (fun _ : Point d => (0:ℝ)) y‖ ≤ _
  simp

/-- No assumptions on the spectrum or on a quantization procedure.
`operator` is the diagonal Fourier multiplier plus multiplication by hV.
All offsets are allowed, including functions of h. -/
theorem poisson {U : Set (Point (n+2))} (V : C(Angle (n+2), ℝ))
    (hV : ContDiff ℝ ∞ (V ∘ project)) (hU : IsOpen U) :
    Prevalent (Cube.shiftOn U) (fun H =>
      (∀ᵐ x ∂volume.restrict U, Jets.Regular H.val x) ∧
      (∀ m : ℝ, Elliptic H m → ∀ a b (J : PhaseWindow volume H.val a b),
        H.val ⁻¹' Icc a b ⊆ U → ∃ hν : J.band.ν ≪ volume, ∀ θ : Offset (n+2),
          (∀ h, IsSelfAdjoint (operator V H.val θ h)) ∧
          (∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (DiscreteBasis (operator V H.val θ h))) ∧
          (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0,
            Enumerates (operator V H.val θ h) (Icc a b) (X h)) ∧
          AllOrigins volume H.val U (operator V H.val θ) (n+2) ∧
          ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0,
            Enumerates (operator V H.val θ h) (Icc a b) (Y h)) →
            Tendsto (fun h => J.absoluteLaw hν (Y h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))) := by
  obtain ⟨D,hD,hp,hk⟩ := (rule V hV).elliptic_poisson hU
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro m he a b J hw
  obtain ⟨hν,hl⟩ := (hp H hH).2 m he (estimates V hV H he.1) a b J hw
  exact ⟨hν,fun θ => ⟨operator_sa V H.val θ,(hl θ (amplitude V) (expansion V hV H m)).2
    (operator V H.val θ) (Eventually.of_forall (weyl V H θ))⟩⟩

end BerryTabor.Toroidal.Angular.Potential
