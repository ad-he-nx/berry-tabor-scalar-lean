module

public import BerryTabor.MatchingWaveBase
public import BerryTabor.RarePolar

@[expose] public section


/-!
# Operator norm bounds from an angular majorant

Split the matrix exactly into weighted shift operators. Summability
of the bounds for these shifts gives a norm-convergent operator sum.
No truncation in the incoming frequency is required.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Polar
open Toroidal Symbol

variable {L : Type} [AddCommGroup L]
    {T : F Unit L →L[ℂ] F Unit L} {B : L → ℝ}

private def diagOp (hB : ∀ l, 0 ≤ B l)
    (ht : ∀ k l, ‖inner ℂ (e () (k+l)) (T (e () k))‖ ≤ B l) (l : L) :
    F Unit L →L[ℂ] F Unit L :=
  Weighted.op ((Equiv.refl Unit).prodCongr (Equiv.subRight l))
    (a := fun i => inner ℂ (e () (i.2+l)) (T (e () i.2))) (hB l)
    (fun i => ht i.2 l)

private theorem diag_le (hB : ∀ l, 0 ≤ B l)
    (ht : ∀ k l, ‖inner ℂ (e () (k+l)) (T (e () k))‖ ≤ B l) (l : L) :
    ‖diagOp hB ht l‖ ≤ B l :=
  ContinuousLinearMap.opNorm_le_bound _ (hB l) fun x =>
    Weighted.act_bound ((Equiv.refl Unit).prodCongr (Equiv.subRight l))
      (a := fun i => inner ℂ (e () (i.2+l)) (T (e () i.2))) (hB l)
      (fun i => ht i.2 l) x

theorem schur (hs : Summable B) (hB : ∀ l, 0 ≤ B l)
    (ht : ∀ k l, ‖inner ℂ (e () (k+l)) (T (e () k))‖ ≤ B l) :
    ‖T‖ ≤ ∑' l, B l := by
  classical
  have hsum := Summable.of_norm_bounded hs (diag_le hB ht)
  have he : T = ∑' l, diagOp hB ht l := by
    apply ext_basis
    intro j k
    cases j
    apply lp.ext
    funext ⟨_,m⟩
    rw [← inner_e,← inner_e]
    have hv := hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ _ (e () k))
    have hh := hv.mapL (innerSL ℂ (e () m))
    have he' : (∑' l, inner ℂ (e () m) (diagOp hB ht l (e () k))) =
        inner ℂ (e () m) ((∑' l, diagOp hB ht l) (e () k)) := hh.tsum_eq
    have hc (l : L) : inner ℂ (e () m) (diagOp hB ht l (e () k)) =
        inner ℂ (e () (m-l+l)) (T (e () (m-l))) * e () k ((),m-l) := by
      rw [inner_e]
      rfl
    rw [← he',tsum_eq_single (m-k)]
    · rw [hc,sub_add_cancel,sub_sub_cancel,e_apply,ite_eq_left rfl,mul_one]
    intro l hl
    have hn : m-l ≠ k := fun he => hl (by rw [← he,sub_sub_cancel])
    rw [hc,e_apply,ite_eq_right (fun he => hn (Prod.mk.inj he).2),mul_zero]
  have hb := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (diag_le hB ht) hs
  rw [he]
  exact (norm_tsum_le_tsum_norm hb).trans (hb.tsum_le_tsum (diag_le hB ht) hs)

theorem matrix_remainder {T : Family (F Unit L →L[ℂ] F Unit L)} {K : ℕ}
    (hs : Summable B) (hB : ∀ l, 0 ≤ B l)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k l,
      ‖inner ℂ (e () (k+l)) (T h (e () k))‖ ≤ B l * h^K) :
    Remainder K T := by
  refine ⟨∑' l, B l,tsum_nonneg hB,?_⟩
  filter_upwards [ht,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  rw [← tsum_mul_right]
  exact schur (hs.mul_right _) (fun l => mul_nonneg (hB l) (by positivity)) hh

end BerryTabor.Polar
