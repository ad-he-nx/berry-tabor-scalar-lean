module

public import BerryTabor.RephaseSupport

@[expose] public section


/-!
# Forward chirp transform at a mixed critical point

There is no expansion error at positive h.  The smooth value at zero
is expressed along the entire moving critical section.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (Parameter)

variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d} {A : Input d → ℂ}
    {k : ℝ × E d → ℂ} {χ : E d → ℂ} {b : Parameter d ℝ → ℂ}
    (G : Generator q p a t) (H : Generator Q P a s)

def tick (y : E d × E d) (h : ℝ) (r : E d × E d) : Parameter d ℝ := (r-y,h)

theorem unpack_test (F : E d → E d) (A : Input d → ℂ)
    (χ : E d → ℂ) (h : ℝ) (J y : E d) :
    let r := project q p t a
    let u := tick r h (y,J)
    physical G H F (Morse.slice (packed r χ A) u) u.1 J h =
      χ y * test G.S t (moved F H.S s) A h J y := by
  dsimp only [tick,physical]
  rw [add_sub_cancel,test,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Morse.slice,packed,unpack,add_sub_cancel,mul_assoc]
  rfl

theorem forward (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (ha : SamePrimitive G H) {V : Set (Parameter d ℝ)} (hV : V ∈ 𝓝 0) :
    let r := project q p t a
    ∃ Y ∈ 𝓝 r.1, ∃ U ∈ 𝓝 (sourcePoint q Q P s a),
    ∃ W ∈ 𝓝 (0 : Parameter d ℝ), ∃ ρ : Parameter d ℝ → ℝ,
      (∀ u ∈ W, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
        Ratio q p Q P F s t (G.z (r + u.1)) (ρ u)) ∧
      ∀ χ : E d → ℂ, tsupport χ ⊆ Y → ContDiff ℝ ∞ χ →
      ∀ A : Input d → ℂ, tsupport A ⊆ U → ContDiff ℝ ∞ A →
      ∃ b : Parameter d ℝ → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ V ∩ W ∧
        (∀ u ∈ W, u.2 = 0 →
          b u = ρ u • packed r χ A (u,point G Q P s u.1)) ∧
        ∀ h : ℝ, 0 < h → ∀ J y,
          χ y * test G.S t (moved F H.S s) A h J y =
            (h:ℂ)^d * (signatureFactor q p Q P s t a : ℂ) * b (tick r h (y,J)) := by
  intro r
  let τ := ContinuousLinearMap.snd ℝ (E d × E d) ℝ
  obtain ⟨D,hD,σ,hσ,hsig,ρ,W,hW,hρ,hE⟩ :=
    exact_physical_density G H F hf hs ha τ hV
  obtain ⟨Y,hY,U,hU,hp⟩ := pack_neighborhood (a := a) r rfl hD
  refine ⟨Y,hY,U,hU,W,hW,ρ,hρ,fun χ hχ hχ' A hA hA' => ?_⟩
  obtain ⟨b,hb,hc,hi,h0,hv⟩ := hE _ (hp χ hχ A hA) (packed_smooth r hχ' hA')
  refine ⟨b,hb,hc,hi,h0,fun h hh J y => ?_⟩
  let u := tick r h (y,J)
  have he := hv u J (show 0 < τ u from hh)
  have hu : project q p t a + u.1 = (y,J) := add_sub_cancel _ _
  rw [PhaseBridge.residual,hu] at he
  rw [← unpack_test G H F A χ h J y,signatureFactor,← hsig,← Maslov.fresnel σ hσ hh]
  simp only [PhaseBridge.oscillation,sub_self,Complex.ofReal_zero,mul_zero,
    zero_div,Complex.exp_zero,mul_one] at he
  exact he

def multiplier (q p Q P : E d × E d → E d) (s t : ℝ) (a : E d × E d) : ℂ :=
  ((t:ℂ)^d)⁻¹ * (signatureFactor q p Q P s t a : ℂ)

theorem forward_state (F : E d → E d)
    (he : ∀ h : ℝ, 0 < h → ∀ J y,
      χ y * test G.S t (moved F H.S s) A h J y =
        (h:ℂ)^d * (signatureFactor q p Q P s t a : ℂ) * b (tick (project q p t a) h (y,J)))
    (k : ℝ × E d → ℂ) {h : ℝ} (hh : 0 < h) (J x : E d) :
    synthesis G.S t (moved F H.S s) A k χ h J x =
    state G.S t (expand (project q p t a) (multiplier q p Q P s t a) k b) h J x := by
  rw [synthesis,← mul_div_assoc,← integral_const_mul,← integral_div,state]
  apply integral_congr_ae
  filter_upwards with y
  rw [he _ hh,Left.wave,expand,multiplier]
  have hn := pow_ne_zero d (Complex.ofReal_ne_zero.mpr hh.ne')
  unfold keyed tick
  dsimp only
  field_simp

end BerryTabor.Canonical.Transport.Rephase
