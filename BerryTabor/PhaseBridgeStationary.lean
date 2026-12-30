module

public import BerryTabor.PhaseBridgeWave
public import BerryTabor.PhaseBridgeSignature
public import BerryTabor.MorseJets

@[expose] public section


/-!
# Uniform transverse stationary phase for different shears

The result applies to the actual difference of the two generating phases.
The two integrations here are in centered linear coordinates on the
physical position and the second mixed position. The first mixed position
and the right action remain parameters. The auxiliary parameter space Z
can contain the left action, Planck parameter, or other smooth parameters.
Only an ordinary localization of the amplitude near the chosen point is
required. Neither a Morse chart nor an asymptotic expansion is input.
-/

noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator q p a s)
    {m : ℕ} (e : E m ≃L[ℝ] (V × V))

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ} (c : Morse.Joint f)

theorem density_pos {u : P} (hu : u ∈ c.base) : 0 < c.density (u,0) := by
  rw [Morse.Joint.density,c.transverse_eq hu hu]
  exact abs_pos.mpr ((c.chart hu).det_ne_zero (c.chart hu).center)

theorem leading {A : P × E m → ℂ} (ha : HasCompactSupport A)
    (hs : tsupport A ⊆ c.domain) (hd : ContDiff ℝ ∞ A)
    {u : P} (hu : u ∈ c.base) :
    jet c.q (c.amplitudes ha hs hd u) 0 = c.density (u,0) • A (u,0) := by
  rw [jet_zero]
  change c.pull A (u,0) = _
  have he : c.e.symm (u,0) = (u,0) := by
    simpa only [c.origin] using c.e.left_inv (c.zero_source u hu)
  rw [Morse.Joint.pull,indicator_of_mem (show (u,(0:E m)) ∈ c.core from ⟨hu,hu⟩),he]

end

variable [FiniteDimensional ℝ V]
variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Every order uses the same fixed signature, domain, and smooth leading
Jacobian. The error constant is independent of both actions, of all smooth
auxiliary parameters in U, and of positive h. -/
def Expansion (profile : V × V → ℝ → Prop) (signs : (Fin m → ℝ) → Prop) : Prop :=
    ∃ D ∈ 𝓝 (0 : ((V × V) × Z) × E m), ∃ U ∈ 𝓝 (0 : (V × V) × Z),
    ∃ (σ : Fin m → ℝ) (ρ : (V × V) × Z → ℝ),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ signs σ ∧
      (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧ profile (project q p t a + u.1) (ρ u)) ∧
      ∀ A : ((V × V) × Z) × E m → ℂ, HasCompactSupport A → tsupport A ⊆ D →
      ContDiff ℝ ∞ A →
      ∃ b : ℕ → (V × V) × Z → ℂ, (∀ j, ContDiff ℝ ∞ (b j)) ∧
        (∀ u ∈ U, b 0 u = ρ u • A (u,0)) ∧
        ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ U, ∀ I : V, ∀ h : ℝ, 0 < h →
          ‖integral G H e (Morse.slice A u) u.1 I h /
            oscillation h (residual G u.1 I) / prefactor (width σ h) -
            ∑ j ∈ Finset.range k, (h:ℂ)^j * b j u‖ ≤ B * h^k

theorem uniform_of_profile (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H)
    (profile : V × V → ℝ → Prop)
    (hprof : ∀ᶠ u in 𝓝 (project q p t a), ∀ g : E m → ℝ, ContDiff ℝ ∞ g →
      (g =ᶠ[𝓝 0] fun y => 2 * transverse H.S s t u (center q p s (G.z u) + e y)) →
      ∀ c : Morse.Chart g, profile u (c.density 0))
    (signs : (Fin m → ℝ) → Prop)
    (hsig : ∀ g : E m → ℝ, ContDiff ℝ ∞ g →
      (g =ᶠ[𝓝 0] fun y => recentered G H e (0,y)) → ∀ c : Morse.Chart g, signs c.q) :
    Expansion G H e Z profile signs := by
  obtain ⟨f,hf,he,hc,D,hD⟩ := extended G H e hs
  let R (x : ((V × V) × Z) × E m) := (x.1.1,x.2)
  have hr : ContDiff ℝ ∞ R := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hp : Tendsto (@Prod.fst (V × V) Z) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hc' : ∀ᶠ u in 𝓝 0, fderiv ℝ (Morse.slice (f ∘ R) u) 0 = 0 := hp.eventually hc
  obtain ⟨c⟩ := Morse.joint_exists D (hf.comp hr) hc' hD
  have h0 : R ⁻¹' good G H e f ∈ 𝓝 0 :=
    (hr.continuous.continuousAt (x := 0)).preimage_mem_nhds (split_phase G H e he ha)
  have ht : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_id (X := V × V))).continuousAt (x := 0) |>.tendsto
  have hv : ∀ᶠ u in 𝓝 (0 : (V × V) × Z), u ∈ c.base →
      profile (project q p t a + u.1) (c.density (u,0)) := by
    filter_upwards [hp.eventually (ht.eventually hprof),hp.eventually (germ_slice G H e he)]
      with u hu hg hc
    rw [Morse.Joint.density,c.transverse_eq hc hc]
    exact hu _ (Morse.smooth_slice (hf.comp hr) u) hg (c.chart hc)
  have hσ : signs c.q := hsig _ (Morse.smooth_slice (hf.comp hr) 0)
    (germ_slice G H e he).self_of_nhds (c.chart c.base_zero)
  let U := {u | u ∈ c.base → profile (project q p t a + u.1) (c.density (u,0))}
  refine ⟨c.domain ∩ R ⁻¹' good G H e f,inter_mem (c.domain_open.mem_nhds c.zero_mem) h0,
    c.base ∩ U,inter_mem (c.base_open.mem_nhds c.base_zero) hv,c.q,fun u => c.density (u,0),c.signs,hσ,?_,?_⟩
  · intro u hu
    exact ⟨density_pos c hu.1,(c.smooth_density (y := (u,0)) ⟨hu.1,hu.1⟩).comp (f := fun z => (z,(0:E m))) u
      (contDiffAt_id.prodMk contDiffAt_const),hu.2 hu.1⟩
  intro A hA hsub hd
  have hin := hsub.trans inter_subset_left
  refine ⟨fun j u => jet c.q (c.amplitudes hA hin hd u) j,
    c.smooth_coefficient hA hin hd, fun _ hu => leading c hA hin hd hu.1,?_⟩
  intro k
  obtain ⟨B,hB,hb⟩ := c.stationary hA hin hd k
  refine ⟨B,hB,fun u hu I h hh => ?_⟩
  have hw : ∀ w ∈ Function.support (Morse.slice A u), (u.1,w) ∈ good G H e f := by
    intro w hw
    exact (hsub (subset_closure (show (u,w) ∈ Function.support A from hw))).2
  rw [extract G H e u.1 hw]
  exact hb u hu.1 h hh

theorem uniform (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    Expansion G H e Z (fun _ _ => True) (fun _ => True) :=
  uniform_of_profile G H e Z hs ha _ (Eventually.of_forall fun _ _ _ _ _ => trivial)
    _ (fun _ _ _ _ => trivial)

/-- In the measure-preserving Euclidean split, the leading Jacobian squared
is exactly the shear prefactor times the ratio of projection determinants. -/
theorem two_shear {d : ℕ} {q p : E d × E d → E d} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    Expansion G H (Bilinear.split d) Z (fun u ρ =>
      ρ^2 * |(jac q p t (G.z u)).det| = (s*t)^d * |(jac q p s (G.z u)).det|)
      (fun σ => RegularPath q p a s t → ∀ h : ℝ, 0 < h →
        prefactor (width σ h) = (h:ℂ)^d) :=
  uniform_of_profile G H (Bilinear.split d) Z hs ha _ (density_ratio G H hs)
    _ (signature_at G H hs)

end BerryTabor.Canonical.PhaseBridge
