module

public import BerryTabor.ChangeSignaturePhase

@[expose] public section


/-!
# Exact mixed integral with its geometric phase corrections

This specializes the moving Morse argument of TransverseExact to the
dimension of the mixed kernel, retaining the chart so its two signature
factors can be evaluated before existential elimination.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace ComplexConjugate
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator Q P a s)
    (F : V → V)
    {d : ℕ} (e : E (d+d) ≃L[ℝ] (V × V))

open PhaseBridge (residual oscillation leading density_pos)
variable [FiniteDimensional ℝ V]
variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]


theorem corrected_exact_local (U₀ : Circle) (hf₀ : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (ha : SamePrimitive G H) (τ : (V × V) × Z →L[ℝ] ℝ) :
    ∃ D ∈ 𝓝 (0 : ((V × V) × Z) × E (d+d)), ∃ U ∈ 𝓝 (0 : (V × V) × Z),
    ∃ (ρ : (V × V) × Z → ℝ),
      (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u) ∧
      ∀ A : ((V × V) × Z) × E (d+d) → ℂ, HasCompactSupport A → tsupport A ⊆ D →
      ContDiff ℝ ∞ A →
      ∃ b : (V × V) × Z → ℂ, ContDiff ℝ ∞ b ∧
        (∀ u ∈ U, τ u = 0 → b u = ρ u • A (u,0)) ∧
        ∀ u ∈ U, ∀ I : V, 0 < τ u →
          conj (Inertia.corrected U₀ q p t a : ℂ) * (Inertia.corrected U₀ Q P s a : ℂ) *
            integral G H F e (Morse.slice A u) u.1 I (τ u) =
            (τ u : ℂ)^d * (b u * oscillation (τ u) (residual G u.1 I)) := by
  obtain ⟨f,hf,he₀,hc,D,hD⟩ := extended G H F e hf₀ hs
  let R (x : ((V × V) × Z) × E (d+d)) := (x.1.1,x.2)
  have hr : ContDiff ℝ ∞ R := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hp : Tendsto (@Prod.fst (V × V) Z) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hc' : ∀ᶠ u in 𝓝 0, fderiv ℝ (Morse.slice (f ∘ R) u) 0 = 0 := hp.eventually hc
  obtain ⟨c⟩ := Morse.joint_exists D (hf.comp hr) hc' hD
  have h0 : R ⁻¹' good G H F e f ∈ 𝓝 0 :=
    (hr.continuous.continuousAt (x := 0)).preimage_mem_nhds (split_phase G H F e he₀ hf₀ ha)

  refine ⟨c.domain ∩ R ⁻¹' good G H F e f,inter_mem (c.domain_open.mem_nhds c.zero_mem) h0,
    c.base,c.base_open.mem_nhds c.base_zero,fun u => c.density (u,0),?_,?_⟩
  · intro u hu
    exact ⟨density_pos c hu,(c.smooth_density (y := (u,0)) ⟨hu,hu⟩).comp
      (f := fun z => (z,(0:E (d+d)))) u (contDiffAt_id.prodMk contDiffAt_const)⟩
  intro A hA hsub hd
  have hin := hsub.trans inter_subset_left

  obtain ⟨b,hb,h0,hval⟩ := c.smooth_extension τ hA hin hd
  refine ⟨b,hb,h0,fun u hu I hh => ?_⟩
  have hw : ∀ w ∈ Function.support (Morse.slice A u), (u.1,w) ∈ good G H F e f := by
    intro w hw
    exact (hsub (subset_closure (show (u,w) ∈ Function.support A from hw))).2

  have hn (i) : c.q i ≠ 0 := by rcases c.signs i with hi|hi <;> rw [hi] <;> norm_num
  have he := hval u hu hh
  change Morse.wave (Morse.slice f u.1) (Morse.slice A u) (τ u) /
    prefactor (width c.q (τ u)) = b u at he
  rw [← extract G H F e u.1 hw I (τ u)] at he
  have hh' := (div_eq_iff (prefactor_ne_zero (width_ne hn hh.ne'))).mp he
  have hcancel := Inertia.joint_cancellation G H e hf₀ hs hf he₀ c U₀ hh
  have hprod : integral G H F e (Morse.slice A u) u.1 I (τ u) =
      prefactor (width c.q (τ u)) * (b u * oscillation (τ u) (residual G u.1 I)) :=
    ((div_eq_iff (Complex.exp_ne_zero _)).mp hh').trans (by unfold PhaseBridge.oscillation; ring)
  rw [hprod,← mul_assoc (_ * _) (prefactor _),hcancel]
end BerryTabor.Canonical.Transport
