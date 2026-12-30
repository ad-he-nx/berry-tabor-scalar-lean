module

public import BerryTabor.PhaseBridgeCenter
public import BerryTabor.PhaseBridgeScale
public import BerryTabor.CanonicalExtension

@[expose] public section


/-!
# Smooth extension of the recentered two-shear phase germ

The parameter is a displacement of the mixed position and the right
action. The transverse displacement is expressed in arbitrary linear
coordinates, so one may subsequently use a Euclidean Morse chart.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q p : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator q p a s)
    (e : W ≃L[ℝ] (V × V))

theorem transverse_smooth {S : V × V → ℝ} (hs : ContDiff ℝ ∞ S) (s t : ℝ) :
    ContDiff ℝ ∞ (fun x : (V × V) × (V × V) => transverse S s t x.1 x.2) := by
  let Z := V × V
  have ha : ContDiff ℝ ∞ (fun x : Z × Z => x.2.2 - x.2.1) :=
    (contDiff_snd.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ (fun x : Z × Z => x.1.1 - x.2.1) :=
    (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
  exact ((hs.comp ((contDiff_snd.comp contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst))).sub
    (contDiff_const.mul (ha.inner ℝ ha))).add (contDiff_const.mul (hb.inner ℝ hb))

theorem smooth_at_parameter {S : V × V → ℝ} (hs : ContDiff ℝ ∞ S) (s t : ℝ)
    (u : V × V) : ContDiff ℝ ∞ (transverse S s t u) :=
  (transverse_smooth hs s t).comp (contDiff_const.prodMk contDiff_id)

def recentered (x : (V × V) × W) :=
  let u := project q p t a + x.1
  2 * transverse H.S s t u (center q p s (G.z u) + e x.2)

theorem shift_smooth (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (recentered G H e) x := by
  let i (x : (V × V) × W) := project q p t a + x.1
  have hi : ContDiff ℝ ∞ i := contDiff_const.add contDiff_fst
  have ht := hi.continuous.continuousAt (x := 0) |>.tendsto
  rw [show i 0 = project q p t a by simp [i]] at ht
  filter_upwards [ht.eventually (center_smooth G s)] with x hx
  have hc := (hx.comp x hi.contDiffAt).add
    (e.contDiff.contDiffAt.comp x contDiffAt_snd)
  exact contDiffAt_const.mul ((transverse_smooth hs s t).contDiffAt.comp x
    (hi.contDiffAt.prodMk hc))

theorem germ_slice {f : (V × V) × W → ℝ} (he : f =ᶠ[𝓝 0] recentered G H e) :
    ∀ᶠ v in 𝓝 0, (fun w => f (v,w)) =ᶠ[𝓝 0] fun w => recentered G H e (v,w) := by
  have hi : Tendsto (fun v : V × V => (v,(0:W))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [hi.eventually (eventually_eventually_nhds.mpr he)] with v hv
  have hj : Tendsto (fun w : W => (v,w)) (𝓝 0) (𝓝 (v,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  exact hj.eventually hv

theorem extended [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hs : ContDiff ℝ ∞ H.S) :
    ∃ f : (V × V) × W → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] recentered G H e ∧
      (∀ᶠ v in 𝓝 0, fderiv ℝ (fun w => f (v,w)) 0 = 0) ∧
      ∃ D : W ≃L[ℝ] (W →L[ℝ] ℝ), D.toContinuousLinearMap =
        (1/2 : ℝ) • fderiv ℝ (fderiv ℝ (fun w => f (0,w))) 0 := by
  obtain ⟨f,hf,he⟩ := smooth_extension (shift_smooth G H e hs)
  have hg := germ_slice G H e he
  refine ⟨f,hf,he,?_,?_⟩
  · have hi : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
      simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
        (continuous_id (X := V × V))).continuousAt (x := 0) |>.tendsto
    filter_upwards [hg,hi.eventually (center_critical G H)] with v hv hc
    let u := project q p t a + v
    let c := center q p s (G.z u)
    let T := transverse H.S s t u
    have ht : ContDiff ℝ ∞ T := smooth_at_parameter hs s t u
    have hd : ContDiff ℝ ∞ (fun b => 2 * T b) := contDiff_const.mul ht
    have h₀ : fderiv ℝ T c = 0 := hc
    have hv' : (fun w => f (v,w)) =ᶠ[𝓝 0] (fun w => 2 * T (c + e w)) := hv
    rw [shift_derivative e (hd.differentiable (by simp) c) hv',scaled_deriv ht,h₀,
      smul_zero,ContinuousLinearMap.zero_comp]
  · have hv := hg.self_of_nhds
    let u := project q p t a
    let c := center q p s (G.z u)
    let T := transverse H.S s t u
    have ht : ContDiff ℝ ∞ T := smooth_at_parameter hs s t u
    have hd : ContDiff ℝ ∞ (fun b => 2 * T b) := contDiff_const.mul ht
    have hv' : (fun w => f (0,w)) =ᶠ[𝓝 0] (fun w => 2 * T (c + e w)) := by
      simpa only [recentered,add_zero] using hv
    exact shift_half e hd hv' (scaled_half ht (center_hess G H).self_of_nhds)

end BerryTabor.Canonical.PhaseBridge
