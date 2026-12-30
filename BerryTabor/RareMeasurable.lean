module

public import BerryTabor.RareSlices

@[expose] public section


/-!
# Measurability of inverse branches with parameters

Strict sublevel sets of the clamped inverse can be described without
making a measurable selection of roots.
-/

open Filter MeasureTheory Set

noncomputable section

namespace BerryTabor.Rare.Branch

lemma lt_inv_iff {a b m : ℝ} (B : Branch a b m) (x e : ℝ) :
    x < B.inv e ↔ x < a ∨ (x < b ∧ B.f x < e) := by
  by_cases h : x < a
  · exact iff_of_true (h.trans_le (B.mem e).1) (Or.inl h)
  have hax := le_of_not_gt h
  rw [or_iff_right h]
  constructor
  · intro hx
    have hxb := hx.trans_le (B.mem e).2
    exact ⟨hxb, (B.mono ⟨hax,hxb.le⟩ (B.mem e) hx).trans_le
      (B.left_bound e (hax.trans_lt hx))⟩
  · rintro ⟨hxb,hf⟩
    by_contra! hle
    have hb := B.right_bound e (hle.trans_lt hxb)
    exact hf.not_ge (hb.trans (B.mono.monotoneOn (B.mem e) ⟨hax,hxb.le⟩ hle))

variable {Z : Type*} [MeasurableSpace Z] {a b : Z → ℝ} {m : ℝ}
    (B : ∀ z, Branch (a z) (b z) m)

lemma inv_measurable (ha : Measurable a) (hb : Measurable b)
    (hf : ∀ x, Measurable (fun z => (B z).f x)) :
    Measurable (fun p : Z × ℝ => (B p.1).inv p.2) := by
  refine measurable_of_Ioi fun x => ?_
  have he : (fun p : Z × ℝ => (B p.1).inv p.2) ⁻¹' Ioi x =
      {p : Z × ℝ | x < a p.1} ∪ ({p | x < b p.1} ∩ {p | (B p.1).f x < p.2}) := by
    ext p
    exact (B p.1).lt_inv_iff x p.2
  rw [he]
  exact (measurableSet_lt measurable_const (ha.comp measurable_fst)).union
    ((measurableSet_lt measurable_const (hb.comp measurable_fst)).inter
      (measurableSet_lt ((hf x).comp measurable_fst) measurable_snd))

lemma joint_density {w : ℝ → ℝ} (hw : Measurable w)
    (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable (fun p : Z × ℝ => (B p.1).f p.2))
    (hj : Measurable (fun p : Z × ℝ => (B p.1).J p.2)) :
    Measurable (fun p : Z × ℝ => (B p.1).density w p.2) := by
  have hi := inv_measurable B ha hb (fun _ => hf.comp measurable_prodMk_right)
  have hJ := hj.comp (measurable_fst.prodMk hi)
  have hl : Measurable (fun p : Z × ℝ => (B p.1).f (a p.1)) := hf.comp (measurable_fst.prodMk (ha.comp measurable_fst))
  have hr : Measurable (fun p : Z × ℝ => (B p.1).f (b p.1)) := hf.comp (measurable_fst.prodMk (hb.comp measurable_fst))
  have hd : MeasurableSet {p : Z × ℝ | p.2 ∈ Icc ((B p.1).f (a p.1)) ((B p.1).f (b p.1))} :=
    (measurableSet_le hl measurable_snd).inter (measurableSet_le measurable_snd hr)
  have h := ((hw.comp hi).div hJ).indicator hd
  convert h using 1
  ext p
  simp only [density, indicator, mem_ofPred_eq, Pi.div_apply, Function.comp_apply]

def slices (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable (fun p : Z × ℝ => (B p.1).f p.2))
    (hj : Measurable (fun p : Z × ℝ => (B p.1).J p.2)) :
    Slices a b m where
  branch := B
  measurable := joint_density B measurable_const ha hb hf hj

end BerryTabor.Rare.Branch
