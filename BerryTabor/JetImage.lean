module

public import BerryTabor.JetSymbol
public import BerryTabor.DivisionFlat

@[expose] public section


/-! # A test symbol flat over one action gives a quantitative column estimate -/

noncomputable section
namespace BerryTabor.Canonical

open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ}

open Division

theorem state_compose_flat (hs : ContDiff ℝ ∞ S) {a : Input m → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    {b : Left.Data m → ℂ} (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) (t : ℝ) :
    ∃ c : Input m → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ u ∈ tsupport c, ∃ x, (u.1,x,u.2.2) ∈ tsupport a) ∧
      (∀ h : ℝ, 0 < h → ∀ J x, Left.action b h x (state S t a h J) = state S t c h J x) ∧
      (∀ (n : ℕ) x y, Flat (2*n) b (0,x,momentum t (x,y)) → Flat n c (0,x,y)) := by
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

  · intro n x y hv
    exact Bilinear.flat_symbol hf hc hp τ rfl (flat_product hs ha hb t x y hv)

namespace Window.Column

variable {d N : ℕ} {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G} {x : E d} {I : ℝ → E d}
    {b : Left.Data d → ℂ} {C D : W.Column}

theorem Image.small (hD : C.Image D b) (hb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b)
    (hf : ∀ y : E d, (y,x) ∈ G.D →
      Flat (2*(2*N)) b (0,q (G.z (y,x)),p (G.z (y,x))))
    (hi : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖I h - x‖ ≤ K*h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖D.normalizedVector h (I h)‖ ≤ B*h^N := by
  obtain ⟨a,ha,ka,hsub,hact,hjet⟩ :=
    state_compose_flat G.smooth C.smooth C.compact hb kb t
  let A : W.Column := ⟨a,ha,ka,by
    intro u hu
    obtain ⟨v,hv⟩ := hsub u hu
    have hh := C.inside hv
    exact hh⟩
  have ht (y : E d) (hy : (y,x) ∈ G.D) :
      Flat (2*N) a (0,q (G.z (y,x)),y,x) := by
    refine hjet (2*N) _ _ ?_
    have he : auxiliary p t G.z (q (G.z (y,x)),y,x) = 0 := by
      rw [(G.good _ hy).auxiliary_eq G.pos.ne',sub_self,smul_zero]
    have hq : p (G.z (y,x)) = momentum t (q (G.z (y,x)),y,x) := sub_eq_zero.mp he
    rw [← hq]
    exact hf y hy
  obtain ⟨B,hB,he⟩ := A.flat_bound ht hi
  refine ⟨B,hB,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  have heq : D.normalizedVector h (I h) = A.normalizedVector h (I h) := by
    apply Lp.ext
    filter_upwards [D.eval_ae h (I h),A.eval_ae h (I h)] with z hz ht'
    rw [hz,ht',← hD.1 h hp,hact h hp]
  rw [heq]
  exact hh

end Window.Column
end BerryTabor.Canonical
