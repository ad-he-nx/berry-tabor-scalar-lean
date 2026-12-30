module

public import BerryTabor.CanonicalEmission
public import BerryTabor.MatchingLocalFourierCanonical

@[expose] public section


/-!
# Auxiliary and incoming support under local left composition

Only the configuration coordinate of the input amplitude can move.
Compactness gives the same support inclusion after closure.
-/

noncomputable section
namespace BerryTabor.Canonical

open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ}

theorem state_compose_supported (hs : ContDiff ℝ ∞ S) {a : Input m → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    {b : Left.Data m → ℂ} (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) (t : ℝ) :
    ∃ c : Input m → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ u ∈ tsupport c, ∃ x, (u.1,x,u.2.2) ∈ tsupport a) ∧
      (∀ h : ℝ, 0 < h → ∀ J x, Left.action b h x (state S t a h J) = state S t c h J x) ∧
      (∀ x y, c (0,x,y) = b (0,x,momentum t (x,y)) * a (0,x,y)) := by
  let τ := ContinuousLinearMap.fst ℝ ℝ (E m × E m × E m)
  have hφ := smooth_phase hs t
  have hf := Left.displaced_smooth hφ
  have hc := Left.product_compact hca hcb
  have hp := Left.product_smooth ha hb
  let c := Bilinear.symbol hf hc hp τ
  have hc' : ContDiff ℝ ∞ c := Bilinear.smooth_symbol hf hc hp τ
  refine ⟨c,hc',Bilinear.compact_symbol hf hc hp τ,?_,?_,?_⟩
  · let π (u : Input m) := (u.1,u.2.2)
    have hπ : Continuous π := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hsub : tsupport c ⊆ π ⁻¹' (π '' tsupport a) := by
      refine closure_minimal ?_ ((hca.image hπ).isClosed.preimage hπ)
      intro u hu
      by_contra hn
      apply hu
      apply Bilinear.supported hf hc hp τ
      intro r
      have hz : a (u.1,u.2.1+r.1,u.2.2) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hn ⟨_,hm,rfl⟩)
      simp only [Left.product,hz,mul_zero]
    intro u hu
    obtain ⟨v,hv,he⟩ := hsub hu
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    exact ⟨v.2.1,by rw [← he₁,← he₂]; exact hv⟩
  · intro h hh J x
    rw [funext (state_eq hs ha t h J),state_eq hs hc' t h J,
      Left.interchange _ hφ ha hca hb hcb]
    apply integral_congr_ae
    filter_upwards with z
    rw [Left.factor,Left.wave]
    unfold c
    rw [Bilinear.exact_symbol hf hc hp τ _ hh]
    rfl
  · intro x y
    unfold c
    rw [Bilinear.zero_symbol hf hc hp τ _ rfl]
    have he : Bilinear.mean (Left.displaced (phase S t)) ((0,x,y),0) = momentum t (x,y) := by
      let g := Bilinear.mean (Left.displaced (phase S t)) ((0,x,y),0) - momentum t (x,y)
      have hh : ⟪g,g⟫ = 0 := by
        unfold g
        rw [inner_sub_left,Left.momentum hφ,Toroidal.FourierLocal.phase_momentum hs,sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
    simp only [Left.product,he,add_zero]

end BerryTabor.Canonical
