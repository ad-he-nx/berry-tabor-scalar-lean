module

public import BerryTabor.TransverseCenter

@[expose] public section


/-! # Parametric Morse reduction of the nonlinear overlap at the critical section -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Set Filter Topology
open PhaseBridge (shift_derivative shift_half scaled_half scaled_deriv)
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator Q P a s)
    (F : V → V) (e : W ≃L[ℝ] (V × V))

def recentered (x : (V × V) × W) :=
  let u := project q p t a + x.1
  2 * transverse F H.S s t u (center q Q P s (G.z u) + e x.2)

theorem shift_smooth (hf : ContDiff ℝ ∞ F) (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (recentered G H F e) x := by
  let i (x : (V × V) × W) := project q p t a + x.1
  have hi : ContDiff ℝ ∞ i := contDiff_const.add contDiff_fst
  have ht := hi.continuous.continuousAt (x := 0) |>.tendsto
  rw [show i 0 = project q p t a by simp [i]] at ht
  filter_upwards [ht.eventually (section_smooth G H)] with x hx
  have hc := (hx.comp x hi.contDiffAt).add
    (e.contDiff.contDiffAt.comp x contDiffAt_snd)
  exact contDiffAt_const.mul ((family_smooth hf hs s t).contDiffAt.comp x
    (hi.contDiffAt.prodMk hc))

theorem germ_slice {f : (V × V) × W → ℝ} (he : f =ᶠ[𝓝 0] recentered G H F e) :
    ∀ᶠ v in 𝓝 0, (fun w => f (v,w)) =ᶠ[𝓝 0] fun w => recentered G H F e (v,w) := by
  have hi : Tendsto (fun v : V × V => (v,(0:W))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [hi.eventually (eventually_eventually_nhds.mpr he)] with v hv
  have hj : Tendsto (fun w : W => (v,w)) (𝓝 0) (𝓝 (v,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  exact hj.eventually hv

theorem extended [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hF : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) :
    ∃ f : (V × V) × W → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] recentered G H F e ∧
      (∀ᶠ v in 𝓝 0, fderiv ℝ (fun w => f (v,w)) 0 = 0) ∧
      ∃ D : W ≃L[ℝ] (W →L[ℝ] ℝ), D.toContinuousLinearMap =
        (1/2 : ℝ) • fderiv ℝ (fderiv ℝ (fun w => f (0,w))) 0 := by
  obtain ⟨f,hf,he⟩ := smooth_extension (shift_smooth G H F e hF.smooth hs)
  have hg := germ_slice G H F e he
  refine ⟨f,hf,he,?_,?_⟩
  · have hi : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
      simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
        (continuous_id (X := V × V))).continuousAt (x := 0) |>.tendsto
    filter_upwards [hg,hi.eventually (critical_section G H hF hs)] with v hv hc
    let u := project q p t a + v
    let c := center q Q P s (G.z u)
    let T := transverse F H.S s t u
    have ht : ContDiff ℝ ∞ T := joint_smooth hF.smooth hs s t u.1 u.2
    have hd : ContDiff ℝ ∞ (fun b => 2 * T b) := contDiff_const.mul ht
    have h₀ : fderiv ℝ T c = 0 := hc.1
    have hv' : (fun w => f (v,w)) =ᶠ[𝓝 0] (fun w => 2 * T (c + e w)) := hv
    rw [shift_derivative e (hd.differentiable (by simp) c) hv',scaled_deriv ht,h₀,
      smul_zero,ContinuousLinearMap.zero_comp]
  · have hv := hg.self_of_nhds
    let u := project q p t a
    let c := center q Q P s (G.z u)
    let T := transverse F H.S s t u
    have ht : ContDiff ℝ ∞ T := joint_smooth hF.smooth hs s t u.1 u.2
    have hd : ContDiff ℝ ∞ (fun b => 2 * T b) := contDiff_const.mul ht
    have hv' : (fun w => f (0,w)) =ᶠ[𝓝 0] (fun w => 2 * T (c + e w)) := by
      simpa only [recentered,add_zero] using hv
    exact shift_half e hd hv' (scaled_half ht (critical_section G H hF hs).self_of_nhds.2)

end BerryTabor.Canonical.Transport
