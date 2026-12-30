module

public import BerryTabor.RephaseFactor

@[expose] public section


/-!
# Exact transfer of normalized local columns

A column supported sufficiently close to the common source point can
be replaced by a column in the receiving chart and a column in the
original chart whose complete h = 0 slice vanishes.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d} {w : E d → ℂ}
    {L R : Set (Input d)}

theorem normalized (G : Generator q p a t) (H : Generator Q P a s)
    (B : Base F w) (hf : Change q p Q P a F) (hx : q a ∈ B.e.source)
    (hg : ContDiff ℝ ∞ G.S) (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H)
    (hl : L ∈ 𝓝 (focus q p t a)) (hr : R ∈ 𝓝 (focus Q P s a)) :
    ∃ U ∈ 𝓝 (focus Q P s a), U ⊆ R ∧
      ∀ A : Input d → ℂ, ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ U →
      ∃ D C : Input d → ℂ,
        ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ tsupport D ⊆ L ∧
        ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧ tsupport C ⊆ R ∧
        (∀ y, G.z (project q p t y) = y → H.z (project Q P s y) = y →
          D (focus q p t y) = factor q p Q P F s t w y * A (focus Q P s y)) ∧
        (∀ y : Point d, C (0,y) = A (0,y)) ∧
        ∀ h : ℝ, 0 < h → ∀ J x, x ∈ B.e.source →
          columnScale d t h * state G.S t D h J x =
            w x * (columnScale d s h * state H.S s C h J (F x)) := by
  obtain ⟨T,hT,ht,he⟩ := B.native G H hf hx hg hs ha hl hr
  obtain ⟨U,hU,hu,h₀⟩ := shrink_inverse H (B.active_near G H hf hx hs) hT
  refine ⟨U,hU,hu.trans ht,fun A hA hAc hAi => ?_⟩
  obtain ⟨D,C,h₁,h₂,h₃,h₄,h₅,h₆,hτ,hz,hv⟩ := he A hA hAc (hAi.trans hu)
  obtain ⟨hp,hk,hi⟩ := rescale_properties (scale d s t : ℂ) h₁ h₂
  refine ⟨_,C,hp,hk,hi.trans h₃,h₄,h₅,h₆,
    B.trace_factor G H (fun _ h => h₀ _ (hAi h)) hτ,hz,fun h hh J x h' => ?_⟩
  rw [rescale_state,← mul_assoc,column_ratio d H.pos G.pos hh,hv h hh J x h',mul_left_comm]

theorem columns (G : Patch q p a t) (H : Patch Q P a s) (W : Window G) (V : Window H)
    (B : Base F w) (hf : Change q p Q P a F) (hx : q a ∈ B.e.source)
    (ha : SamePrimitive G.toGenerator H.toGenerator)
    (hl : L ∈ 𝓝 (focus q p t a)) (hr : R ∈ 𝓝 (focus Q P s a)) :
    ∃ U ∈ 𝓝 (focus Q P s a), U ⊆ R ∧ ∀ A : V.Column, tsupport A.a ⊆ U →
      ∃ (D : W.Column) (C : V.Column),
        tsupport D.a ⊆ L ∧ tsupport C.a ⊆ R ∧
        (∀ y, G.z (project q p t y) = y → H.z (project Q P s y) = y →
          D.trace y = factor q p Q P F s t w y * A.trace y) ∧
        (∀ y : Point d, C.a (0,y) = A.a (0,y)) ∧
        ∀ h : ℝ, 0 < h → ∀ J x, x ∈ B.e.source →
          columnScale d t h * state G.S t D.a h J x =
            w x * (columnScale d s h * state H.S s C.a h J (F x)) := by
  obtain ⟨U,hU,hu,he⟩ := normalized G.toGenerator H.toGenerator B hf hx G.smooth H.smooth ha
    (inter_mem hl W.enlarge.near) (inter_mem hr V.enlarge.near)
  refine ⟨U,hU,hu.trans inter_subset_left,fun A hA => ?_⟩
  obtain ⟨D,C,h₁,h₂,h₃,h₄,h₅,h₆,hτ,hz,hv⟩ := he A.a A.smooth A.compact hA
  exact ⟨⟨D,h₁,h₂,h₃.trans inter_subset_right⟩,⟨C,h₄,h₅,h₆.trans inter_subset_right⟩,
    h₃.trans inter_subset_left,h₆.trans inter_subset_left,hτ,hz,hv⟩

end BerryTabor.Canonical.Transport.Rephase
