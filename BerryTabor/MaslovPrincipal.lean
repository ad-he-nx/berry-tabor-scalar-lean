module

public import BerryTabor.MaslovDensity
public import BerryTabor.MaslovBundle

@[expose] public section


/-!
# Principal coefficient in angle coordinates

Choose one smooth half-density for each mixed projection. For all
localized smooth test amplitudes the leading term, transformed back to
angles, equals their value on the critical set after column scaling.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Stationary Filter Topology PhaseBridge
open scoped ContDiff

variable {d : ℕ} {a : E d × E d} {s t : ℝ} {q p : E d × E d → E d}
    (G : Generator q p a t) (H : Generator q p a s)

def HalfAmplitude (b : E d × E d → ℝ) : Prop :=
  ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 (project q p t a)] half G.z

theorem half_lift {δ : E d} (R : Generator q p (a+(δ,0)) s)
    (m : Match q p q p a δ) {b : E d × E d → ℝ} (hb : HalfAmplitude R b) :
    HalfAmplitude (liftGenerator R m 0) b := by
  refine ⟨hb.1,?_⟩
  rw [m.projects]
  filter_upwards [hb.2,R.target] with y hy hR
  have he : fderiv ℝ (back R.z δ) y = fderiv ℝ R.z y :=
    ((hR.1.1.differentiableAt (by simp)).hasFDerivAt.sub_const (δ,(0:E d))).fderiv
  change b y = half (back R.z δ) y
  rw [hy,half,half,he]

theorem half_germ {b c : E d × E d → ℝ} (hb : HalfAmplitude G b) (hc : HalfAmplitude H c) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ ρ : ℝ, 0 < ρ →
      ρ^2 * |(jac q p t (G.z u)).det| = (s*t)^d * |(jac q p s (G.z u)).det| →
      ρ * b u * c ((center q p s (G.z u)).2,u.2) *
        |(jac q p t (G.z u)).det| = Real.sqrt ((s*t)^d) := by
  have hz := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hz
  have hp := ((generator_map G).derivative s).continuousAt.tendsto.comp hz
  filter_upwards [G.target,hb.2,hp.eventually hc.2,half_mixed G H] with u hu hy hc' hm
  have he : (center q p s (G.z u)).2 = (project q p s (G.z u)).1 := rfl
  have he' := congrArg Prod.snd hu.1.2.2.1
  have hi : ((center q p s (G.z u)).2,u.2) = project q p s (G.z u) := Prod.ext he (by exact he'.symm)
  rw [hy,hi]
  rw [hi] at hm
  simp only [Function.comp_apply] at hc'
  rw [hc']
  exact hm

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def densityProduct (_G : Generator q p a t) (b c : E d × E d → ℝ)
    (A : Parameter d Z × (E d × E d) → ℂ) (w : Parameter d Z × (E d × E d)) : ℂ :=
  let u := project q p t a + w.1.1
  (b u * c (w.2.2,u.2)) • A w

def Principal (s : ℝ) (K : Kernel d) (test : E d → ℝ → Prop)
    (b c : E d × E d → ℝ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  ∃ D ∈ 𝓝 ((0 : Parameter d Z),center q p s a), ∃ U ∈ 𝓝 (0 : Parameter d Z),
    ∀ A : Parameter d Z × (E d × E d) → ℂ, tsupport A ⊆ D → ContDiff ℝ ∞ A →
    ∃ B : ℕ → Parameter d Z → ℂ, (∀ j, ContDiff ℝ ∞ (B j)) ∧
      (∀ u ∈ U, |(jac q p t (G.z (project q p t a + u.1))).det| • B 0 u =
        Real.sqrt ((s*t)^d) • A (u,point G s u.1)) ∧
      ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ U, ∀ I : E d, ∀ h : ℝ, 0 < h →
        test (project q p t a + u.1).2 h →
        ‖K (Morse.slice (densityProduct G b c A) u) u.1 I h /
          PhaseBridge.oscillation h (residual G u.1 I) / (h:ℂ)^d -
          ∑ j ∈ Finset.range k, (h:ℂ)^j * B j u‖ ≤ M * h^k

theorem principal_series {b c : E d × E d → ℝ} (hb : HalfAmplitude G b) (hc : HalfAmplitude H c)
    {K : Kernel d} {test : E d → ℝ → Prop} (h : Series G Z s K test) :
    Principal G s K test b c Z := by
  obtain ⟨D,hD,U,hU,ρ,hρ,hE⟩ := h
  have ht : Tendsto (fun u : Parameter d Z => project q p t a + u.1)
      (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_fst (Y := Z))).continuousAt (x := 0) |>.tendsto
  obtain ⟨W,hW,hm⟩ := (ht.eventually (half_germ G H hb hc)).exists_mem
  refine ⟨D,hD,U ∩ W,inter_mem hU hW,fun A hA hA' => ?_⟩
  have hsub : tsupport (densityProduct G b c A) ⊆ tsupport A := by
    apply closure_mono
    intro x hx
    by_contra hn
    have hz : A x = 0 := not_ne_iff.mp hn
    exact hx (by simp [densityProduct,hz])
  have hd : ContDiff ℝ ∞ (densityProduct G b c A) := by
    have h₁ := hb.1
    have h₂ := hc.1
    unfold densityProduct
    fun_prop
  obtain ⟨B,hB,h0,herr⟩ := hE _ (hsub.trans hA) hd
  refine ⟨B,hB,?_,?_⟩
  · intro u hu
    obtain ⟨hp,_,he⟩ := hρ u hu.1
    have hi := hm u hu.2 (ρ u) hp he
    rw [h0 u hu.1,densityProduct,smul_smul,smul_smul,← hi]
    simp only [point]
    congr 1
    ring
  · intro k
    obtain ⟨M,hM,he⟩ := herr k
    exact ⟨M,hM,fun u hu => he u hu.1⟩

end BerryTabor.Canonical.Maslov
