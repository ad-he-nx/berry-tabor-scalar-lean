module

public import BerryTabor.TransverseResidual

@[expose] public section


/-!
# Uniform expansion across a nonlinear coordinate change

The compact amplitude may vary with the two actions, with h, and with
additional smooth parameters. A single signature and smooth coefficients
work for all finite truncation orders. The sign of the physical amplitude
is not identified by the positivity of the leading Jacobian.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator Q P a s)
    (F : V → V)
    {m : ℕ} (e : E m ≃L[ℝ] (V × V))

open PhaseBridge (residual oscillation leading density_pos)
variable [FiniteDimensional ℝ V]
variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Every order uses the same fixed signature, domain, and smooth leading
Jacobian. The error constant is independent of both actions, of all smooth
auxiliary parameters in U, and of positive h. -/
def Expansion : Prop :=
    ∃ D ∈ 𝓝 (0 : ((V × V) × Z) × E m), ∃ U ∈ 𝓝 (0 : (V × V) × Z),
    ∃ (σ : Fin m → ℝ) (ρ : (V × V) × Z → ℝ),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧
      (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u) ∧
      ∀ A : ((V × V) × Z) × E m → ℂ, HasCompactSupport A → tsupport A ⊆ D →
      ContDiff ℝ ∞ A →
      ∃ b : ℕ → (V × V) × Z → ℂ, (∀ j, ContDiff ℝ ∞ (b j)) ∧
        (∀ u ∈ U, b 0 u = ρ u • A (u,0)) ∧
        ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ U, ∀ I : V, ∀ h : ℝ, 0 < h →
          ‖integral G H F e (Morse.slice A u) u.1 I h /
            oscillation h (residual G u.1 I) / prefactor (width σ h) -
            ∑ j ∈ Finset.range k, (h:ℂ)^j * b j u‖ ≤ B * h^k


theorem uniform (hf₀ : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (ha : SamePrimitive G H) : Expansion G H F e Z := by
  obtain ⟨f,hf,he,hc,D,hD⟩ := extended G H F e hf₀ hs
  let R (x : ((V × V) × Z) × E m) := (x.1.1,x.2)
  have hr : ContDiff ℝ ∞ R := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hp : Tendsto (@Prod.fst (V × V) Z) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hc' : ∀ᶠ u in 𝓝 0, fderiv ℝ (Morse.slice (f ∘ R) u) 0 = 0 := hp.eventually hc
  obtain ⟨c⟩ := Morse.joint_exists D (hf.comp hr) hc' hD
  have h0 : R ⁻¹' good G H F e f ∈ 𝓝 0 :=
    (hr.continuous.continuousAt (x := 0)).preimage_mem_nhds (split_phase G H F e he hf₀ ha)

  refine ⟨c.domain ∩ R ⁻¹' good G H F e f,inter_mem (c.domain_open.mem_nhds c.zero_mem) h0,
    c.base,c.base_open.mem_nhds c.base_zero,c.q,fun u => c.density (u,0),c.signs,?_,?_⟩
  · intro u hu
    exact ⟨density_pos c hu,(c.smooth_density (y := (u,0)) ⟨hu,hu⟩).comp
      (f := fun z => (z,(0:E m))) u (contDiffAt_id.prodMk contDiffAt_const)⟩
  intro A hA hsub hd
  have hin := hsub.trans inter_subset_left
  refine ⟨fun j u => jet c.q (c.amplitudes hA hin hd u) j,
    c.smooth_coefficient hA hin hd, fun _ hu => leading c hA hin hd hu,?_⟩
  intro k
  obtain ⟨B,hB,hb⟩ := c.stationary hA hin hd k
  refine ⟨B,hB,fun u hu I h hh => ?_⟩
  have hw : ∀ w ∈ Function.support (Morse.slice A u), (u.1,w) ∈ good G H F e f := by
    intro w hw
    exact (hsub (subset_closure (show (u,w) ∈ Function.support A from hw))).2
  rw [extract G H F e u.1 hw]
  exact hb u hu h hh

end BerryTabor.Canonical.Transport
