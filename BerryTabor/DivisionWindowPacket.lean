module

public import BerryTabor.DivisionWindowReading

@[expose] public section


/-!
# Unwrapping an arbitrary compactly localized character

The lifted amplitude is supported over precisely the chosen torus
patch, including in the presence of the larger spatial cutoff.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a : ℝ → E d × E d → ℂ} {H : X → ℝ} {σ : Plane.Spatial d} {N : ℕ}
    {W : ChartWindow P}

namespace Tile
variable (T : Tile P) {f g : SquareCut (Angle d)}
open Rare.Box (Label)


def central (T : Tile P) (f : SquareCut (Angle d)) :=
  rep T.o '' tsupport f.val

theorem central_compact (hf : tsupport f.val ⊆ T.domain) : IsCompact (T.central f) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn (T.rep_continuous.mono hf)

def tested (f : SquareCut (Angle d)) (n : Label d) (x : E d) :=
  (T.ρ.val x : ℂ) * ((f.val (torus x) : ℂ) * mFourier n (torus x))

theorem tested_smooth (hs : ContDiff ℝ ∞ (f.val ∘ Angular.project)) (n : Label d) :
    ContDiff ℝ ∞ (T.tested f n) :=
  (Complex.ofRealCLM.contDiff.comp T.ρ.smooth).mul
    ((Complex.ofRealCLM.contDiff.comp (hs.comp (coord d).contDiff)).mul
      ((Windows.character_smooth n).comp (coord d).contDiff))

theorem tested_support (hf : tsupport f.val ⊆ T.domain) (n : Label d) :
    tsupport (T.tested f n) ⊆ T.central f := by
  refine closure_minimal ?_ (T.central_compact hf).isClosed
  intro x hx
  have hh : T.ρ.val x ≠ 0 := Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)
  have he : f.val (torus x) ≠ 0 :=
    Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul (right_ne_zero_of_mul hx))
  exact ⟨_,subset_closure he,rep_torus (interior_subset (T.small (T.inner (subset_closure hh))))⟩


def packet (hs : ContDiff ℝ ∞ (f.val ∘ Angular.project))
    (hf : tsupport f.val ⊆ T.domain) (n : Label d) : Amp d :=
  let hc : HasCompactSupport (T.tested f n) :=
    (T.central_compact hf).of_isClosed_subset (isClosed_tsupport _) (T.tested_support hf n)
  hc.toSchwartzMap (T.tested_smooth hs n)

def native (f : SquareCut (Angle d)) : Vec d →L[ℂ] PhysicalSpace d :=
  T.pre.comp (f.op volume)

theorem packet_eq (hs : ContDiff ℝ ∞ (f.val ∘ Angular.project))
    (hf : tsupport f.val ⊆ T.domain) (n : Label d) :
    (T.packet hs hf n).toLp 2 = T.native f (mFourierBasis n) := by
  have he : f.op volume (mFourierBasis n) =ᵐ[volume]
      (fun t => (f.val t : ℂ) * mFourier n t) := by
    rw [coe_mFourierBasis]
    filter_upwards [f.op_apply (mFourierLp 2 n),coeFn_mFourierLp 2 n] with x hx hw
    rw [hx,hw]
  apply Lp.ext
  filter_upwards [(T.packet hs hf n).coeFn_toLp (p := 2) (by norm_num),T.pre_ae he] with x hx he
  rw [hx,native,ContinuousLinearMap.comp_apply,he]
  rfl

end Tile
end BerryTabor.Canonical.Unity
