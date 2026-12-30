module

public import BerryTabor.ChangeSignatureGeometry
public import BerryTabor.ChangeSignatureMorse
public import BerryTabor.TransverseShift

@[expose] public section


/-!
# Nonlinear configuration changes at arbitrary regular shears

The signature is the difference of the signatures of the two leaf
forms. This formula does not require either unsheared projection to be
regular. Each form separately may have a radical.
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Module
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {F : V → V}
    (G : Generator q p a t) (H : Generator Q P a s)

include G in
theorem decomposition (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) (x y : V) :
    diagonal (curvature q p Q P a F H.S s t) (graph q Q P s a x + upright Q P s a y) =
      contact q p t a x + (-contact Q P s a) y := by
  let B := curvature q p Q P a F H.S s t
  let L := graph q Q P s a
  let R := upright Q P s a
  have hp : B (L x) (R y) = 0 := graph_perp G H hf hs x (axisAt Q P s a y)
  have he : B (R y) (L x) = 0 := by
    have hh := ((field_smooth H hf hs t).contDiffAt (x := center q Q P s a)).isSymmSndFDerivAt
      (by simp) (R y) (L x)
    exact hh.trans hp
  have hu : B (L x) (L x) = contact q p t a x := by
    have hi : L x = (axis q a x,0) + (0,axisAt Q P s a x) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [show B (L x) (L x) = B (L x) ((axis q a x,0) + (0,axisAt Q P s a x)) from
      congrArg (B (L x)) hi,map_add,show B (L x) (0,axisAt Q P s a x) = 0 from
        graph_perp G H hf hs _ _,add_zero]
    exact graph_axis G H hf hs _ _
  have hv : B (R y) (R y) = (-contact Q P s a) y := by
    have hh := vertical_axis H hf hs t y (axisAt Q P s a y)
    rw [real_inner_comm] at hh
    exact hh
  change B (L x + R y) (L x + R y) = _
  rw [map_add B,add_apply,map_add,map_add,hp,he,hu,hv,add_zero,zero_add]

def projectionIndex (q p : V × V → V) (t : ℝ) (a : V × V) := index (contact q p t a)

include G in
theorem difference [FiniteDimensional ℝ V] (hf : Change q p Q P a F)
    (hs : ContDiff ℝ ∞ H.S)
    (hn : let A := diagonal (curvature q p Q P a F H.S s t)
          sigPos A + sigNeg A = finrank ℝ (V × V)) :
    index (diagonal (curvature q p Q P a F H.S s t)) =
      projectionIndex q p t a - projectionIndex Q P s a := by
  have hl : Function.Injective (graph q Q P s a) := fun _ _ he =>
    axis_injective H (congrArg Prod.snd he)
  have hr : Function.Injective (upright Q P s a) := fun _ _ he =>
    axis_injective H (congrArg Prod.snd he)
  rw [halves hl hr finrank_prod hn (decomposition G H hf hs),index_neg]
  rfl

variable [FiniteDimensional ℝ V] {m : ℕ} (e : E m ≃L[ℝ] (V × V))

theorem chart_comparison (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    {g : E m → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] fun y => recentered G H F e (0,y)) (c : Morse.Chart g) :
    ∑ i, c.q i = projectionIndex q p t a - projectionIndex Q P s a := by
  let T := field q p a F H.S s t
  let b := center q Q P s a
  have ht : ContDiff ℝ ∞ T := field_smooth H hf hs _
  have hd : ContDiff ℝ ∞ (fun w => 2 * T w) := contDiff_const.mul ht
  have he' : g =ᶠ[𝓝 0] fun y => 2 * T (b + e y) := by
    simpa only [recentered,add_zero,G.source.self_of_nhds] using! he
  have hz : fderiv ℝ T b = 0 := by
    have hv := (critical_section G H hf hs).self_of_nhds.1
    rw [G.source.self_of_nhds] at hv
    exact hv
  have hg₀ : fderiv ℝ g 0 = 0 := by
    rw [PhaseBridge.shift_derivative e (hd.differentiable (by simp) b) he',
      PhaseBridge.scaled_deriv ht,hz,smul_zero,ContinuousLinearMap.zero_comp]
  have hB (x y : E m) : fderiv ℝ (fderiv ℝ g) 0 x y =
      2 * curvature q p Q P a F H.S s t (e x) (e y) := by
    rw [PhaseBridge.shift_hessian e hd he',PhaseBridge.second_scale ht]
    rfl
  obtain ⟨hn,hsig⟩ := chart_index c hg hg₀ e _ hB
  exact hsig.trans (difference G H hf hs hn)

end BerryTabor.Canonical.Transport.Inertia
