module

public import BerryTabor.RephaseFubini

@[expose] public section


/-!
# The returning amplitude for a general phase

The full value at h = 0 is computed even away from the critical
graph. Support in both the base and the retained variables is tracked.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open Bilinear (oscillation)

variable {d : ℕ} {φ : Point d → ℝ} {S : E d × E d → ℝ} {A : Input d → ℂ}
    {k : ℝ × E d → ℂ} {χ : E d → ℂ} {t : ℝ}

def site (φ : Point d → ℝ) (t : ℝ) (u : Input d) : E d :=
  t • Bilinear.mean (Left.displaced (tilted φ t)) (u,0)

theorem site_smooth (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    ContDiff ℝ ∞ (site φ t) :=
  ((Bilinear.mean_smooth (Left.displaced_smooth (tilted_smooth hφ t))).comp
    (contDiff_id.prodMk contDiff_const)).const_smul t

def box (V : Set (ℝ × E d)) (U : Set (E d × E d)) : Set (Input d) :=
  {u | (u.1,u.2.1) ∈ V ∧ u.2.2 ∈ U}

theorem box_closed {V : Set (ℝ × E d)} {U : Set (E d × E d)}
    (hv : IsClosed V) (hu : IsClosed U) : IsClosed (box V U) :=
  (hv.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (hu.preimage continuous_snd.snd)

theorem return_amplitude (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (ht : t ≠ 0) :
    ∃ C : Input d → ℂ, ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧
      tsupport C ⊆ box (tsupport k) ((fun u : Input d => u.2.2) '' tsupport A) ∧
      (∀ y : Point d, C (0,y) = k (0,y.1) * χ (site φ t (0,y)) * A (0,y)) ∧
      ∀ h : ℝ, 0 < h → ∀ J x, Left.action (symbol k χ t) h x (emit (tilted φ t) A h J) =
        emit (tilted φ t) C h J x := by
  let τ := ContinuousLinearMap.fst ℝ ℝ (Point d)
  have he := tilted_smooth hφ t
  have hf := Left.displaced_smooth he
  have hb := symbol_smooth hk hχ t
  have hb' := symbol_compact hkc hχc ht
  have hh := Left.product_compact hc hb'
  have hs := Left.product_smooth ha hb
  let C := Bilinear.symbol hf hh hs τ
  have hd : ContDiff ℝ ∞ C := Bilinear.smooth_symbol hf hh hs τ
  refine ⟨C,hd,Bilinear.compact_symbol hf hh hs τ,?_,?_,?_⟩
  · refine closure_minimal ?_ (box_closed (isClosed_tsupport _)
      (hc.image continuous_snd.snd).isClosed)
    intro u hu
    by_contra hn
    apply hu
    apply Bilinear.supported hf hh hs τ
    intro w
    by_contra hz
    refine hn ⟨subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),?_⟩
    exact ⟨(u.1,u.2.1+w.1,u.2.2),subset_closure (right_ne_zero_of_mul hz),rfl⟩
  · intro y
    unfold C
    rw [Bilinear.zero_symbol hf hh hs τ _ rfl]
    simp only [Left.product,symbol,add_zero,site]
  intro h hp J x
  rw [funext (emit_eq he ha h J),emit_eq he hd h J x,
    Left.interchange _ he ha hc hb hb']
  apply integral_congr_ae
  filter_upwards with z
  rw [Left.factor,Left.wave]
  exact congrArg (· * _) (Bilinear.exact_symbol hf hh hs τ (h,x,z) hp).symm

theorem emit_tilt (φ : Point d → ℝ) (C : Input d → ℂ)
    (t h : ℝ) (J x : E d) :
    emit (tilted φ t) C h J x * oscillation h (-chirp t x) = emit φ C h J x := by
  rw [emit,emit,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [Left.wave,Left.wave,mul_assoc,← Left.character,tilted,add_neg_cancel_right]

theorem exact_return (hS : ContDiff ℝ ∞ S) (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (ht : 0 < t) :
    ∃ C : Input d → ℂ, ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧
      tsupport C ⊆ box (tsupport k) ((fun u : Input d => u.2.2) '' tsupport A) ∧
      (∀ y : Point d, C (0,y) = k (0,y.1) * χ (site φ t (0,y)) * A (0,y)) ∧
      ∀ h : ℝ, 0 < h → ∀ J x, synthesis S t φ A k χ h J x = emit φ C h J x := by
  obtain ⟨C,hd,hC,hi,h0,hv⟩ := return_amplitude hφ ha hc hk hkc hχ hχc ht.ne'
  refine ⟨C,hd,hC,hi,h0,fun h hh J x => ?_⟩
  rw [← action_eq hS hφ ha hc hk hkc hχ hχc ht, hv h hh, emit_tilt]

end BerryTabor.Canonical.Transport.Rephase
