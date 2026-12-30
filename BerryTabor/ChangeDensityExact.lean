module

public import BerryTabor.ChangeSignatureComparison
public import BerryTabor.ChangeDensity
public import BerryTabor.TransverseExact

@[expose] public section


/-!
# Exact stationary flow with its leading Jacobian

A single positive smooth density, specified by the projection and
configuration determinants, works at all nearby angular parameters.
The equality for positive time uses the exact stationary flow.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

open PhaseBridge (residual oscillation density_pos jac Parameter)

def Ratio (q p Q P : E d × E d → E d) (F : E d → E d) (s t : ℝ)
    (x : E d × E d) (ρ : ℝ) : Prop :=
  ρ^2 * (|(fderiv ℝ F (q x)).det| * |(jac q p t x).det|) =
    (s*t)^d * |(jac Q P s x).det|

theorem exact_local_density (hf₀ : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (ha : SamePrimitive G H) (τ : (E d × E d) × Z →L[ℝ] ℝ) :
    ∃ D ∈ 𝓝 (0 : ((E d × E d) × Z) × E (d+d)), ∃ U ∈ 𝓝 (0 : (E d × E d) × Z),
    ∃ (σ : Fin (d+d) → ℝ) (ρ : (E d × E d) × Z → ℝ),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧
      (∑ i, σ i = Inertia.projectionIndex q p t a - Inertia.projectionIndex Q P s a) ∧
      (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
        Ratio q p Q P F s t (G.z (project q p t a + u.1)) (ρ u)) ∧
      ∀ A : ((E d × E d) × Z) × E (d+d) → ℂ, HasCompactSupport A → tsupport A ⊆ D →
      ContDiff ℝ ∞ A →
      ∃ b : (E d × E d) × Z → ℂ, ContDiff ℝ ∞ b ∧
        (∀ u ∈ U, τ u = 0 → b u = ρ u • A (u,0)) ∧
        ∀ u ∈ U, ∀ I : E d, 0 < τ u →
          integral G H F (Bilinear.split d) (Morse.slice A u) u.1 I (τ u) =
            prefactor (width σ (τ u)) * (b u * oscillation (τ u) (residual G u.1 I)) := by
  obtain ⟨f,hf,he,hc,D,hD⟩ := extended G H F (Bilinear.split d) hf₀ hs
  let R (x : ((E d × E d) × Z) × E (d+d)) := (x.1.1,x.2)
  have hr : ContDiff ℝ ∞ R := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hp : Tendsto (@Prod.fst (E d × E d) Z) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hc' : ∀ᶠ u in 𝓝 0, fderiv ℝ (Morse.slice (f ∘ R) u) 0 = 0 := hp.eventually hc
  obtain ⟨c⟩ := Morse.joint_exists D (hf.comp hr) hc' hD
  have h0 : R ⁻¹' good G H F (Bilinear.split d) f ∈ 𝓝 0 :=
    (hr.continuous.continuousAt (x := 0)).preimage_mem_nhds (split_phase G H F (Bilinear.split d) he hf₀ ha)

  have ht : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_id (X := E d × E d))).continuousAt (x := 0) |>.tendsto
  let U := {u : Parameter d Z | u ∈ c.base ∧
    Ratio q p Q P F s t (G.z (project q p t a + u.1)) (c.density (u,0))}
  have hU : U ∈ 𝓝 0 := by
    filter_upwards [c.base_open.mem_nhds c.base_zero,
      hp.eventually (ht.eventually (density_ratio G H F hf₀ hs)),
      hp.eventually (germ_slice G H F (Bilinear.split d) he)] with u hu hd hg
    refine ⟨hu,?_⟩
    rw [Morse.Joint.density,c.transverse_eq hu hu]
    exact hd _ (Morse.smooth_slice (hf.comp hr) u) hg (c.chart hu)
  refine ⟨c.domain ∩ R ⁻¹' good G H F (Bilinear.split d) f,
    inter_mem (c.domain_open.mem_nhds c.zero_mem) h0,U,hU,c.q,fun u => c.density (u,0),
    c.signs,?_,?_,?_⟩
  · exact Inertia.chart_comparison G H (Bilinear.split d) hf₀ hs
      (Morse.smooth_slice (hf.comp hr) 0) (germ_slice G H F (Bilinear.split d) he).self_of_nhds
      (c.chart c.base_zero)
  · intro u hu
    exact ⟨density_pos c hu.1,(c.smooth_density (y := (u,0)) ⟨hu.1,hu.1⟩).comp
      (f := fun z => (z,(0:E (d+d)))) u (contDiffAt_id.prodMk contDiffAt_const),hu.2⟩
  intro A hA hsub hd
  have hin := hsub.trans inter_subset_left

  obtain ⟨b,hb,h0,hval⟩ := c.smooth_extension τ hA hin hd
  refine ⟨b,hb,fun u hu => h0 u hu.1,fun u hu I hh => ?_⟩
  have hw : ∀ w ∈ Function.support (Morse.slice A u), (u.1,w) ∈ good G H F (Bilinear.split d) f := by
    intro w hw
    exact (hsub (subset_closure (show (u,w) ∈ Function.support A from hw))).2

  have hn (i) : c.q i ≠ 0 := by rcases c.signs i with hi|hi <;> rw [hi] <;> norm_num
  have he := hval u hu.1 hh
  change Morse.wave (Morse.slice f u.1) (Morse.slice A u) (τ u) /
    prefactor (width c.q (τ u)) = b u at he
  rw [← extract G H F (Bilinear.split d) u.1 hw I (τ u)] at he
  have hh' := (div_eq_iff (prefactor_ne_zero (width_ne hn hh.ne'))).mp he
  exact ((div_eq_iff (Complex.exp_ne_zero _)).mp hh').trans (by unfold PhaseBridge.oscillation; ring)
end BerryTabor.Canonical.Transport
