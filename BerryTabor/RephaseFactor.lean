module

public import BerryTabor.RephaseScale

@[expose] public section


/-! # Exact normalized trace, including points outside the active support -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (jac)
variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d}
    {w : E d → ℂ} {A D : Input d → ℂ}
    (G : Generator q p a t) (H : Generator Q P a s)

namespace Base
variable (B : Base F w)

def active (q p Q P : E d × E d → E d) (s t : ℝ) (a x : E d × E d) : Prop :=
  q x ∈ B.e.source ∧ F (q x) = Q x ∧ (fderiv ℝ F (q x)).det ≠ 0 ∧
  (jac q p t x).det ≠ 0 ∧ signatureFactor q p Q P s t x = signatureFactor q p Q P s t a

include G in
theorem active_near (hf : Change q p Q P a F) (hx : q a ∈ B.e.source)
    (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ x in 𝓝 a, B.active q p Q P s t a x := by
  have hc := (Inertia.canonical G).1.continuousAt
  filter_upwards [hc.eventually (B.e.open_source.eventually_mem hx),hf.lifted,
    hf.regular,Inertia.recenter_near G,Inertia.index_near G H (Bilinear.split d) hf hs]
    with x h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁,h₂.1,invertible_det h₃,?_,?_⟩
  · rw [mixed_axis_det]
    exact invertible_det (Inertia.axis_injective h₄.choose)
  · rw [signatureFactor,h₅,signatureFactor]

theorem trace_factor
    (hs : ∀ u ∈ tsupport A, B.active q p Q P s t a (H.z u.2.2))
    (hr : RawTrace G H F (move B.e w A) D) (x : E d × E d)
    (hg : G.z (project q p t x) = x) (hh : H.z (project Q P s x) = x) :
    rescale (scale d s t : ℂ) D (focus q p t x) =
      factor q p Q P F s t w x * A (focus Q P s x) := by
  have h := hr x hg hh
  by_cases hx : B.active q p Q P s t a x
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx
    have hu : move B.e w A (sourcePoint q Q P s x) =
        w (q x) * A (focus Q P s x) := by
      rw [move_inside (show (sourcePoint q Q P s x).2.1 ∈ B.e.source from h₁)]
      simp only [sourcePoint,B.agrees h₁,h₂,focus]
    rw [hu] at h
    rcases h with ⟨hz,he⟩ | ⟨m,hm,hr,he⟩
    · rw [rescale,he,factor,mul_assoc _ (w (q x)),hz,mul_zero,mul_zero]
    have hz : multiplier q p Q P s t a = multiplier q p Q P s t x := by
      rw [multiplier,multiplier,h₅]
    rw [rescale,he,hz,Complex.real_smul,factor]
    linear_combination w (q x) * A (focus Q P s x) *
      scale_multiplier H.pos G.pos hm h₃ h₄ hr
  have hu (v : E d) : A (0,v,project Q P s x) = 0 := by
    by_contra hn
    have hx' := hs (0,v,project Q P s x) (subset_closure hn)
    exact hx (by simpa only [hh] using hx')
  have hz : move B.e w A (sourcePoint q Q P s x) = 0 := by
    by_cases hq : q x ∈ B.e.source
    · rw [move_inside (show (sourcePoint q Q P s x).2.1 ∈ B.e.source from hq)]
      simp only [sourcePoint,hu,mul_zero]
    exact move_outside hq
  have he : D (focus q p t x) = 0 := by
    rcases h with h | ⟨m,_,_,he⟩
    · exact h.2
    rw [he,hz,smul_zero,mul_zero]
  rw [rescale,he,mul_zero,show A (focus Q P s x) = 0 from hu _,mul_zero]

end Base
end BerryTabor.Canonical.Transport.Rephase
