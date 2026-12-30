module

public import BerryTabor.CanonicalProduct
public import BerryTabor.MatchingLocalFourierSupport

@[expose] public section


/-! # Exact left action in a common local coordinate system -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} {W : Window F}

open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Window.Column
variable (C D : W.Column)


def Image (b : Left.Data m → ℂ) : Prop :=
  (∀ h : ℝ, 0 < h → ∀ J x, Left.action b h x (state F.S t C.a h J) = state F.S t D.a h J x) ∧
  ∀ u, D.trace u = b (0,q u,p u) * C.trace u

theorem image {b : Left.Data m → ℂ} (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ D : W.Column, C.Image D b := by
  obtain ⟨c,hc,kc,hi,he,hp⟩ :=
    state_compose_supported F.smooth C.smooth C.compact hb hcb t
  have hh : tsupport c ⊆ W.enlarge.U := by
    intro u hu
    obtain ⟨x,hx⟩ := hi _ hu
    have hz := C.inside hx
    exact hz
  refine ⟨⟨c,hc,kc,hh⟩,he,fun u => ?_⟩
  have hm : momentum t (q u,project q p t u) = p u := by
    simp [momentum,project,inv_smul_smul₀ F.pos.ne']
  change c (0,q u,project q p t u) = _ * C.a _
  rw [hp,hm]
  rfl

variable {C D}

theorem Image.principal {b : Left.Data m → ℂ} (hi : C.Image D b) (hu : C.normalized)
    (R : Product C D) :
    ∀ᶠ u in 𝓝 r, R.b ((0,u.2,u.2),u.1) = b (0,q u,p u) := by
  filter_upwards [R.leading,hu] with u hv he
  rw [hv,hi.2,mul_left_comm,← mul_smul_comm,he,mul_one]

theorem Image.square {b : Left.Data m → ℂ} (hi : C.Image D b) (hu : C.normalized)
    (R : Product D D) :
    ∀ᶠ u in 𝓝 r, R.b ((0,u.2,u.2),u.1) =
      conj (b (0,q u,p u)) * b (0,q u,p u) := by
  filter_upwards [R.leading,hu] with u hv he
  rw [hv,hi.2,map_mul,mul_mul_mul_comm,← mul_smul_comm,he,mul_one]

end Window.Column
end BerryTabor.Canonical
