module

public import BerryTabor.TransportCoordinates
public import BerryTabor.TransportPacket

@[expose] public section


/-!
One physical chart may be measured in another.  The shift, shear and the
configuration maps may be chosen separately on each patch.  The smooth
weight c may include the square root of the Jacobian on the cutoff.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross
open scoped ContDiff

variable {d : ℕ} {X : Type} {L : Set (E d)} {S : Set X}
    {physical source : E d × E d → X}
    {q p : E d × E d → E d} {r : E d × E d} {t : ℝ}
    {G : Patch q p r t} {W : Window G}
    {f : E d → E d} {c : E d → ℂ}

/-- Coordinate compatibility is an equality of points of the phase manifold
    along the support of the configuration cutoff. -/
def Compatible (physical source : E d × E d → X) (f : E d → E d) (c : E d → ℂ) :=
  ∀ x ∈ tsupport c, ∀ ξ, physical (x,covector f x ξ) = source (f x,ξ)

def pull (A : W.Column) (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)
    (hφ : Compatible physical source f c) (hL : InTube source G L S) :
    Packet physical L S where
  φ := moved f G.S t
  a := movedAmplitude f c A.a
  t := t
  pos := G.pos
  smooth := moved_smooth hf G.smooth t
  regular := by
    have ha := A.smooth
    unfold movedAmplitude change
    fun_prop
  compact := amplitude_compact hf.continuous kc A.compact
  image h x y I ha hI hs := by
    obtain ⟨hx,hy⟩ := amplitude_support hf.continuous ha
    have hm : (y,I) ∈ G.D := W.enlarge.inside _ (A.inside hy)
    obtain ⟨he,hg⟩ := moved_critical hf (G.good _ hm) G.pos.ne' x hs
    refine ⟨_,?_,hg⟩
    rw [hφ x hx,he]
    exact hL _ hm hI

theorem emit_pull (A : W.Column) (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)
    (hφ : Compatible physical source f c) (hL : InTube source G L S)
    (h : ℝ) (I x : E d) :
    (pull A hf hc kc hφ hL).emit h I x = c x * state G.S t A.a h I (f x) := by
  rw [state,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change c x * A.a (h,f x,y,I) * Bilinear.oscillation h (phase G.S t (f x,y,I)) =
    c x * (A.a (h,f x,y,I) * Bilinear.oscillation h (phase G.S t (f x,y,I)))
  exact mul_assoc _ _ _

/-- The measured column, including the original semiclassical normalization. -/
theorem col_pull (A : W.Column) (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)
    (hφ : Compatible physical source f c) (hL : InTube source G L S)
    (h : ℝ) (I : E d) :
    ∀ᵐ x ∂(volume : Measure (E d)), ((pull A hf hc kc hφ hL).col h I) x =
      c x * (columnScale d t h * state G.S t A.a h I (f x)) := by
  let B := pull A hf hc kc hφ hL
  filter_upwards [Lp.coeFn_smul (columnScale d t h) ((B.mem h I).toLp _),
    (B.mem h I).coeFn_toLp] with x hx hy
  change (columnScale d t h • (B.mem h I).toLp _ : PhysicalSpace d) x = _
  rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  unfold B
  rw [emit_pull,mul_left_comm]

end BerryTabor.Canonical.Transport
