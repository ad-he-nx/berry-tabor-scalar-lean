module

public import BerryTabor.MatchingWaveBasis
public import BerryTabor.MatchingWaveReadout

@[expose] public section


/-!
# Discrete spectrum and exact enumeration

The resolvent compactness bound is used on every finite energy window.
The diagonal lower bound persists up to the norm of the perturbation.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →ₗ.[ℂ] H} {c : ℝ} {K : H →L[ℂ] H}

theorem finite_of_orthonormal_compact (b : HilbertBasis κ ℂ H)
    {A : Set κ} {C : Set H} (hc : IsCompact C) (ha : ∀ i ∈ A, b i ∈ C) :
    A.Finite := by
  obtain ⟨s,_,hs,hc'⟩ := hc.finite_cover_balls (e := 1/2) (by norm_num)
  have he (i : A) : ∃ z : s, dist (b i.val) z.val < 1/2 := by
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hc' (ha _ i.property))
    exact ⟨⟨z,hz⟩,hz'⟩
  choose z hz using he
  have hi : Function.Injective z := by
    intro i j hij
    by_contra hn
    have hu := hz i
    rw [hij] at hu
    have hd : dist (b i.val) (b j.val) < 1 := by
      have h := dist_triangle_right (b i.val) (b j.val) (z j).val
      linarith [hz j]
    have hn' := b.orthonormal.inner_eq_zero
      (show i.val ≠ j.val from fun he => hn (Subtype.ext he))
    have h := norm_inner_le_norm (𝕜 := ℂ) (b i.val) (b i.val - b j.val)
    rw [inner_sub_right,hn',sub_zero,inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one] at h
    simp only [one_pow,RCLike.ofReal_one,norm_one,one_mul] at h
    exact hd.not_ge (by rwa [dist_eq_norm])
  have := hs.to_subtype
  exact Finite.of_injective z hi

theorem Inverts.finite_window (h : Inverts P c K)
    (b : HilbertBasis κ ℂ H) (q : κ → ℝ)
    (hb : ∀ i, ∃ hi : b i ∈ P.domain, P ⟨b i,hi⟩ = (q i : ℂ) • b i)
    (R : ℝ) : {i | |q i| ≤ R}.Finite := by
  obtain ⟨C,hc,hc'⟩ := h.compact.image_closedBall_subset_compact (R + |c|)
  apply finite_of_orthonormal_compact b hc
  intro i hi
  obtain ⟨hx,he⟩ := hb i
  have hh := h.left ⟨b i,hx⟩
  refine hc' ⟨_,?_,hh⟩
  rw [Metric.mem_closedBall,dist_zero_right,he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,b.orthonormal.norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hi
  · rw [norm_smul,b.orthonormal.norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem perturbed_lower_bound (b : HilbertBasis κ ℂ H) {a : κ → ℝ} {m : ℝ}
    (hm : ∀ i, m ≤ a i) {B : H →L[ℂ] H} {t : ℝ} {x : H}
    (hx : x ∈ eigenspace (perturbed b a B) t) (hn : ‖x‖ = 1) :
    m - ‖B‖ ≤ t := by
  by_contra ht
  have hr : 0 < m-t := by linarith [norm_nonneg B]
  obtain ⟨hx,he⟩ := hx
  let y : (multiplier b a).domain := ⟨x,hx⟩
  have hdiag (k) : inner ℂ (b k) (multiplier b a y) = (a k : ℂ) * inner ℂ (b k) x :=
    multiplier_coeff b a y k
  have hout (i) (_ : i ∉ (∅ : Finset κ)) : m-t ≤ |t - a i| := by
    exact (show m-t ≤ -(t-a i) by linarith [hm i]).trans (neg_le_abs _)
  have hc := window_error b a ∅ x (multiplier b a y) t (m-t) hr hout hdiag
  change B x + multiplier b a y = _ at he
  rw [← he,show multiplier b a y - (B x + multiplier b a y) = -B x by abel,norm_neg] at hc
  simp only [window,Finset.sum_empty,sub_zero,hn,mul_one] at hc
  have h := hc.trans (B.le_opNorm _)
  rw [hn,mul_one] at h
  linarith

/-- A full Hilbert eigenbasis, with only finitely many labels below
any finite threshold. -/
structure DiscreteBasis (P : H →ₗ.[ℂ] H) where
  Index : Type
  basis : HilbertBasis Index ℂ H
  level : Index → ℝ
  dom : ∀ i, basis i ∈ P.domain
  eigen : ∀ i, P ⟨basis i,dom i⟩ = (level i : ℂ) • basis i
  finite : ∀ R : ℝ, {i | level i ≤ R}.Finite

variable [CompleteSpace H]

theorem perturbed_discrete (b : HilbertBasis κ ℂ H) {a : κ → ℝ}
    (ha : ∀ R : ℝ, {i | a i ≤ R}.Finite) {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) :
    Nonempty (DiscreteBasis (perturbed b a B)) := by
  obtain ⟨c,K,h⟩ := compact_resolvent b ha hB
  obtain ⟨ι,v,q,he⟩ := h.realBasis
  obtain ⟨m,hm⟩ := lower_bound ha
  have hl (i) : m - ‖B‖ ≤ q i := perturbed_lower_bound b hm
    (B := B) (x := v i) (he i) (v.orthonormal.norm_eq_one i)
  refine ⟨⟨ι,v,q,fun i => (he i).choose,fun i => (he i).choose_spec,fun R => ?_⟩⟩
  refine (h.finite_window v q he (max R (‖B‖-m))).subset ?_
  intro i hi
  change |q i| ≤ max R (‖B‖ - m)
  apply abs_le.mpr
  exact ⟨by linarith [hl i,le_max_right R (‖B‖-m)], le_trans hi (le_max_left _ _)⟩

namespace DiscreteBasis

variable (D : DiscreteBasis P) (u v : ℝ)

omit [CompleteSpace H] in
theorem finite_band : {i | D.level i ∈ Icc u v}.Finite :=
  (D.finite v).subset (fun _ hi => hi.2)

def band : SpectralBand where
  K := D.Index
  energy := D.level
  J := Icc u v
  labels := (D.finite_band u v).toFinset
  mem _ := Set.Finite.mem_toFinset _

theorem enumerates (hp : IsSelfAdjoint P) :
    Enumerates P (Icc u v) (D.band u v).read := by
  let S := D.band u v
  refine ⟨fun i => (S.mem _).mp i.property,?_⟩
  intro t ht
  let s : Finset D.Index := S.labels.filter (fun k => S.energy k = t)
  have he (k : D.Index) : k ∈ s ↔ D.level k = t := by
    erw [Finset.mem_filter]
    exact and_iff_right_of_imp fun hk => (S.mem k).mpr (show S.energy k ∈ Icc u v from hk ▸ ht)
  constructor
  · rw [eigenspace_eq_span D.basis D.level P hp D.dom D.eigen t s he]
    exact Module.Finite.span_of_finite ℂ (finite_range _)
  rw [eigenspace_finrank D.basis D.level P hp D.dom D.eigen t s he]
  change (S.labels.attach.filter fun i => S.energy i.val = t).card = _
  rw [Finset.filter_attach (fun k => S.energy k = t),Finset.card_map,Finset.card_attach]
  rfl

end DiscreteBasis

end BerryTabor.Toroidal
