module

public import BerryTabor.RephaseNative

@[expose] public section


/-!
# Exact state transfer between two native charts

The original and the returned envelopes coincide at h = 0 on the
entire source chart, including off the critical graph.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d} {L R : Set (Input d)}
    {w : E d → ℂ} {A : Input d → ℂ}
    (G : Generator q p a t) (H : Generator Q P a s)

namespace Base
variable (B : Base F w)

theorem native_neighborhood (hf : Change q p Q P a F) (hx : q a ∈ B.e.source)
    (hr : R ∈ 𝓝 (focus Q P s a)) :
    ∃ M ∈ 𝓝 (sourcePoint q Q P s a), M ⊆ (chart B.e).source ∧ chart B.e '' M ⊆ R ∧
      ∀ D ∈ 𝓝 (sourcePoint q Q P s a), D ⊆ M →
        ∃ U ∈ 𝓝 (focus Q P s a), U ⊆ R ∧ U ⊆ (chart B.e).target ∧ (chart B.e).symm '' U ⊆ D := by
  have hc : sourcePoint q Q P s a ∈ (chart B.e).source := chart_source.mpr hx
  have he := B.at_source (s := s) hf hx
  obtain ⟨M,hM,hi,ho⟩ := chart_restrict hc (he.symm ▸ hr)
  refine ⟨M,hM,hi,ho,fun D hD hd => ?_⟩
  have ht := (chart B.e).map_source hc
  rw [he] at ht
  have hback : chart B.e.symm (focus Q P s a) = sourcePoint q Q P s a := by
    rw [chart_symm,← he,(chart B.e).left_inv hc]
  obtain ⟨U,hU,hU',hu⟩ := chart_restrict (e := B.e.symm)
    (x := focus Q P s a) (by rwa [chart_symm]) (hback.symm ▸ hD)
  rw [chart_symm] at hU' hu
  refine ⟨U,hU,?_,hU',hu⟩
  exact fun u h => ho ⟨_,hd (hu ⟨u,h,rfl⟩),(chart B.e).right_inv (hU' h)⟩

set_option maxHeartbeats 600000 in
theorem native (hf : Change q p Q P a F) (hx : q a ∈ B.e.source)
    (hg : ContDiff ℝ ∞ G.S) (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H)
    (hl : L ∈ 𝓝 (focus q p t a)) (hr : R ∈ 𝓝 (focus Q P s a)) :
    ∃ U ∈ 𝓝 (focus Q P s a), U ⊆ R ∧
      ∀ A : Input d → ℂ, ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ U →
      ∃ D C : Input d → ℂ,
        ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ tsupport D ⊆ L ∧
        ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧ tsupport C ⊆ R ∧
        RawTrace G H F (move B.e w A) D ∧ (∀ y : Point d, C (0,y) = A (0,y)) ∧
        ∀ h : ℝ, 0 < h → ∀ J x, x ∈ B.e.source →
          state G.S t D h J x = w x * state H.S s C h J (F x) := by
  obtain ⟨M,hM,hi,ho,hD⟩ := B.native_neighborhood hf hx hr
  obtain ⟨T,hT,ht,hE⟩ := transfer G H hf hg hs ha hl hM
  obtain ⟨U,hU,hu,hc,hd⟩ := hD T hT ht
  refine ⟨U,hU,hu,fun A hA hAc hAi => ?_⟩
  have hm := hAi.trans hc
  obtain ⟨hm₁,hm₂,hm₃⟩ := move_regular (B.direct hf.smooth) B.smooth hA hAc hm
  obtain ⟨D,C,h₁,h₂,h₃,h₄,h₅,h₆,hτ,h₀,he⟩ :=
    hE _ hm₁ hm₂ (hm₃.trans ((image_mono hAi).trans hd))
  obtain ⟨hp,hk,hr'⟩ := B.push_right h₄ h₅ (h₆.trans hi) ((image_mono h₆).trans ho)
  refine ⟨D,_,h₁,h₂,h₃,hp,hk,hr',hτ,B.unmove_zero hm h₀,fun h hh J x h' => ?_⟩
  exact (he h hh J x).trans (B.emit_right _ _ _ _ _ _ h')

end Base

theorem shrink_inverse {Ω : Set (E d × E d)} (hΩ : Ω ∈ 𝓝 a)
    (hr : R ∈ 𝓝 (focus Q P s a)) :
    ∃ U ∈ 𝓝 (focus Q P s a), U ⊆ R ∧ ∀ u ∈ U, H.z u.2.2 ∈ Ω := by
  have hz := H.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [H.source.self_of_nhds] at hz
  have h : Tendsto (fun u : Input d => H.z u.2.2) (𝓝 (focus Q P s a)) (𝓝 a) :=
    hz.comp (continuous_snd.snd.continuousAt (x := focus Q P s a)).tendsto
  exact ⟨_,inter_mem hr (h hΩ),inter_subset_left,fun _ hu => hu.2⟩

end BerryTabor.Canonical.Transport.Rephase
