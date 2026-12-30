module

public import BerryTabor.ReadingLink
public import BerryTabor.ChangeDensityCanonical

@[expose] public section


/-!
# The intersection detected by stationary packet products

Each phase has its own auxiliary label. At stationarity the two
configuration points agree in the measurement coordinates, and their
covectors agree after cotangent pullback. This step requires no choice
of action origin or primitive.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open Set Filter Topology Stationary Toroidal
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {q p Q P : E d × E d → E d} {t s : ℝ} {a b : E d × E d}
    (G : Patch q p a t) (H : Patch Q P b s)
    {f F : E d → E d} {u : Arena d}

def leftMixed (u : Arena d) := (u.2.1,u.1.2.1)
def rightMixed (u : Arena d) := (u.2.2.2,u.1.2.2)

theorem graph_intersection (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hu : stationary (delta (moved f G.S t) (moved F H.S s)) u)
    (hy : leftMixed u ∈ G.D) (hz : rightMixed u ∈ H.D) :
    let l := G.z (leftMixed u)
    let r := H.z (rightMixed u)
    let x := u.2.2.1
    f x = q l ∧ F x = Q r ∧ covector f x (p l) = covector F x (P r) := by
  intro l r x
  have hl := moved_smooth hf G.smooth t
  have hr := moved_smooth hF H.smooth s
  obtain ⟨hlx,hlp⟩ := moved_critical hf (G.good _ hy) G.pos.ne' x
    (auxiliary_left hl hr hu)
  obtain ⟨hrx,hrp⟩ := moved_critical hF (H.good _ hz) H.pos.ne' x
    (auxiliary_right hl hr hu)
  refine ⟨hlx,hrx,?_⟩
  apply ext_inner_right ℝ
  intro w
  exact (hlp w).symm.trans ((stationary_eq hl hr hu w 0 0).trans (hrp w))

theorem graph_native (hF : ContDiff ℝ ∞ F)
    (hu : stationary (delta (phase G.S t) (moved F H.S s)) u)
    (hy : leftMixed u ∈ G.D) (hz : rightMixed u ∈ H.D) :
    let l := G.z (leftMixed u)
    let r := H.z (rightMixed u)
    u.2.2.1 = q l ∧ F (q l) = Q r ∧ covector F (q l) (P r) = p l := by
  intro l r
  have hi : moved id G.S t = phase G.S t := rfl
  have hu' : stationary (delta (moved id G.S t) (moved F H.S s)) u := by rwa [hi]
  obtain ⟨hx,hp,hq⟩ := graph_intersection G H contDiff_id hF hu' hy hz
  change u.2.2.1 = q l at hx
  rw [hx] at hp hq
  refine ⟨hx,hp,hq.symm.trans ?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [covector_apply,fderiv_id]
  rfl

theorem wave_delta (φ ψ : Integration d → ℝ) (u : Arena d) :
    Nonstationary.wave (slice (delta φ ψ) u.1) u.1.1 u.2 =
      Bilinear.oscillation u.1.1
        (ψ (u.2.2.1,rightMixed u) - φ (u.2.2.1,leftMixed u)) := by
  unfold Nonstationary.wave slice delta Bilinear.oscillation leftMixed rightMixed
  congr 1
  push_cast
  ring

end BerryTabor.Canonical.Transport.Integral
