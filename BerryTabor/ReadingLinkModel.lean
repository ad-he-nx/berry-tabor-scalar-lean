module

public import BerryTabor.ReadingLinkChart

@[expose] public section


/-!
# Scalar products of measured packets admit localized integral models

The two phases may be measured in a third chart. The matching condition
involves only canonical images and the action primitive at common points.
The amplitude acquires the inverse Jacobian of the first measurement.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open Set Filter Topology Stationary Toroidal
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f g F : E d → E d}
    {q p Q P : E d × E d → E d} {t s : ℝ} {a b : E d × E d}
    {G : Patch q p a t} {H : Patch Q P b s}
    {θ : Offset d} {S : E d × E d → ℝ}
    {X : Type} {L R : Set (E d)} {Y Z : Set X} {physical : E d × E d → X}

theorem onPatch_moved {W : Window G} (A : W.Column) (hf : Continuous f) (c : E d → ℂ) :
    OnPatch G (movedAmplitude f c A.a) := by
  intro u hu
  obtain ⟨_,hy⟩ := amplitude_support hf hu
  have hh := A.inside hy
  exact W.enlarge.inside _ hh

theorem localized_packet (A : Packet physical L Y) (B : Packet physical R Z)
    (c : Fiber.Chart (physicalMap f))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F)
    (hG : Deck.Aligned G S) (hH : Deck.Aligned H S) (hJ : Joined G H F θ S)
    (hu : A.φ = moved f G.S t) (hv : B.φ = moved g H.S s)
    (ha : OnPatch G A.a) (hb : OnPatch H B.a)
    (hi : tsupport (product A.a B.a A.t B.t ∘ restore) ⊆ c.domain)
    (he : ∀ u ∈ tsupport (product A.a B.a A.t B.t),g u.2.2.1 = F (f u.2.2.1)) :
    ∃ K : Localized θ, ∀ h : ℝ, 0 < h → ∀ I J : E d,
      inner ℂ (A.col h I) (B.col h J) = value K.φ K.a h I J := by
  have hl : ContDiff ℝ ∞ (phase G.S t) := moved_smooth (f:=id) contDiff_id G.smooth t
  have hs := product_smooth A.regular B.regular A.t B.t
  have hk := product_compact A.compact B.compact A.t B.t
  obtain ⟨hd,hk',hsub⟩ := rechart_props c hk hs hi
  have hc : Covered θ (delta (phase G.S t) (moved F H.S s))
      (recharted c (product A.a B.a A.t B.t)) := by
    apply covered_of_joined G H F θ S hF hG hH hJ
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hsub hw
    obtain ⟨hy,hz⟩ := product_supported hv
    exact ⟨ha _ hy,hb _ hz⟩
  refine ⟨⟨_,_,delta_smooth hl (moved_smooth hF H.smooth s),hd,hk',hc⟩,?_⟩
  intro h hh I J
  rw [A.scalar B hh,hu,hv]
  exact rechart_value c G H hf hg hF hk hs hi he h I J

theorem physicalMap_chart (hf : ContDiff ℝ ∞ f) (w : Arranged d)
    (hi : Function.Injective (fderiv ℝ f w.2)) :
    ∃ c : Fiber.Chart (physicalMap f), w ∈ c.domain := by
  apply Fiber.chart_exists (hf.comp contDiff_snd)
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).prodMk
    (((hf.differentiable (by simp) w.2).hasFDerivAt).comp w (hasFDerivAt_snd (𝕜 := ℝ) (p := w)))
  rw [show fderiv ℝ (Fiber.total (f ∘ (Prod.snd : Arranged d → E d))) w = _ from he.fderiv]
  intro x y heq
  have hl := congrArg Prod.fst heq
  have hr := congrArg Prod.snd heq
  exact Prod.ext hl (hi hr)

end BerryTabor.Canonical.Transport.Integral
