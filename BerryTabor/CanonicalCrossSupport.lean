module

public import BerryTabor.CanonicalCross

@[expose] public section


/-! # Smoothness and support of the cross-patch oscillatory integral

The two action parameters range independently over compact sets. All
derivatives in the common integration variable depend continuously on
both parameters and on the semiclassical parameter.
-/

noncomputable section
namespace BerryTabor.Canonical.Cross

open Stationary Set
open scoped ContDiff ComplexConjugate RealInnerProductSpace

variable {d : ℕ} {L R : Set (E d)} {S T : E d × E d → ℝ} {a b : Input d → ℂ}

private theorem scaled_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) :
    ContDiff ℝ ∞ (fun w : Triple d => (2 * Real.pi) * phase S t w) := by
  apply contDiff_const.mul
  apply (hs.comp contDiff_snd).sub
  apply contDiff_const.mul
  exact (contDiff_snd.fst.sub contDiff_fst).inner ℝ
    (contDiff_snd.fst.sub contDiff_fst)

private theorem left_args (e : Split d) :
    Cube.Family (fun (u : Params L R) (v : E (d+(d+d))) =>
      ((e v).1,(e v).2.1,u.2.1.val)) :=
  (Cube.Family.constant e.contDiff.fst).prodMk
    ((Cube.Family.constant e.contDiff.snd.fst).prodMk
      (Cube.Family.param (u := fun u : Params L R => u.2.1.val) (by fun_prop)))

private theorem right_args (e : Split d) :
    Cube.Family (fun (u : Params L R) (v : E (d+(d+d))) =>
      ((e v).1,(e v).2.2,u.2.2.val)) :=
  (Cube.Family.constant e.contDiff.fst).prodMk
    ((Cube.Family.constant e.contDiff.snd.snd).prodMk
      (Cube.Family.param (u := fun u : Params L R => u.2.2.val) (by fun_prop)))

theorem left_family (e : Split d) (hs : ContDiff ℝ ∞ S) (t : ℝ) :
    Cube.Family (left (L := L) (R := R) e S t) :=
  (Cube.Family.constant (scaled_smooth hs t)).comp (left_args e)

theorem right_family (e : Split d) (ht : ContDiff ℝ ∞ T) (s : ℝ) :
    Cube.Family (right (L := L) (R := R) e T s) :=
  (Cube.Family.constant (scaled_smooth ht s)).comp (right_args e)

theorem amp_family (e : Split d) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    Cube.Family (amp (L := L) (R := R) e a b) := by
  have hh : Cube.Family (fun (u : Params L R) (_ : E (d+(d+d))) => u.1) :=
    Cube.Family.param continuous_fst
  have h : ContDiff ℝ ∞ (fun x : ℂ × ℂ => conj x.1 * x.2) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd
  exact (Cube.Family.constant h).comp
    (((Cube.Family.constant ha).comp (hh.prodMk (left_args e))).prodMk
      ((Cube.Family.constant hb).comp (hh.prodMk (right_args e))))

/-- Both original amplitudes must be in their topological supports, even
at boundary points where the common integrand may already vanish. -/
theorem amp_tsupport (e : Split d) {u : Params L R} {v : E (d+(d+d))}
    (h : (u,v) ∈ tsupport (Function.uncurry (amp e a b))) :
    (u.1,(e v).1,(e v).2.1,u.2.1.val) ∈ tsupport a ∧
      (u.1,(e v).1,(e v).2.2,u.2.2.val) ∈ tsupport b := by
  let f (z : Params L R × E (d+(d+d))) : Input d :=
    (z.1.1,(e z.2).1,(e z.2).2.1,z.1.2.1.val)
  let g (z : Params L R × E (d+(d+d))) : Input d :=
    (z.1.1,(e z.2).1,(e z.2).2.2,z.1.2.2.val)
  have hc : IsClosed (f ⁻¹' tsupport a ∩ g ⁻¹' tsupport b) :=
    ((isClosed_tsupport _).preimage (by unfold f; fun_prop)).inter
      ((isClosed_tsupport _).preimage (by unfold g; fun_prop))
  refine closure_minimal ?_ hc h
  intro z hz
  change conj (a (f z)) * b (g z) ≠ 0 at hz
  have ha : a (f z) ≠ 0 := fun h' => hz (by simp [h'])
  have hb : b (g z) ≠ 0 := right_ne_zero_of_mul hz
  exact ⟨subset_closure ha,subset_closure hb⟩

theorem amp_compact (e : Split d) (hL : IsCompact L) (hR : IsCompact R)
    (ka : HasCompactSupport a) (kb : HasCompactSupport b) :
    HasCompactSupport (Function.uncurry (amp (L := L) (R := R) e a b)) := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let g (z : (Input d × Input d) × L × R) : Params L R × E (d+(d+d)) :=
    ((z.1.1.1,z.2),e.symm (z.1.1.2.1,z.1.1.2.2.1,z.1.2.2.2.1))
  have hg : Continuous g := by unfold g; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact
    (((ka.prod kb).prod isCompact_univ).image hg) ?_
  rintro ⟨u,v⟩ huv
  obtain ⟨ha,hb⟩ := amp_tsupport e (u := u) (v := v) (a := a) (b := b) (subset_closure huv)
  exact ⟨((_,_),u.2),⟨⟨ha,hb⟩,mem_univ _⟩,by simp [g]⟩

end BerryTabor.Canonical.Cross
