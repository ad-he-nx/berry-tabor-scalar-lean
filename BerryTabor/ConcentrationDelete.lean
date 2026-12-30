module

public import BerryTabor.ConcentrationInterpolation
public import BerryTabor.SpectralBand

@[expose] public section


/-!
# Restoring discarded labels for the mesh comparison

A comparison of two full grids also compares the first one with any
subsample of the second, provided the missing labels have vanishing mass.
No matching is required for the missing labels.
-/

open Filter MeasureTheory Topology Set

noncomputable section

namespace BerryTabor

/-- An inclusion of the retained labels in the original spectrum,
preserving every individual level. -/
structure Retention (X Y : Spectrum) where
  embed : Y.Label ↪ X.Label
  level : ∀ i, X.level (embed i) = Y.level i

namespace Coupling

variable {X Y Z : Spectrum} (m : Coupling X Y) (e : Retention Y Z)

open scoped Classical in
def retain : Coupling X Z where
  J := {i : m.J // m.right i ∈ range e.embed}
  finite := inferInstance
  left :=
    { toFun := fun i => m.left i.val
      inj' := fun _ _ h => Subtype.ext (m.left.injective h) }
  right :=
    { toFun := fun i => Classical.choose i.property
      inj' := by
        intro i j h
        apply Subtype.ext
        apply m.right.injective
        exact (Classical.choose_spec i.property).symm.trans
          ((congrArg e.embed h).trans (Classical.choose_spec j.property)) }

theorem retain_close {t : ℝ} (h : m.Close t) : (m.retain e).Close t := by
  intro i
  have he : e.embed ((m.retain e).right i) = m.right i.val :=
    Classical.choose_spec i.property
  rw [← e.level,he]
  exact h i.val

theorem retain_size : (m.retain e).size ≤ m.size := by
  classical
  exact Nat.cast_le.mpr <| Fintype.card_le_of_injective
    (fun i : (m.retain e).J => i.val) Subtype.val_injective

theorem retain_defect :
    (m.retain e).defect ≤ m.defect + (Y.size - Z.size) := by
  classical
  let I := {i : m.J // m.right i ∉ range e.embed}
  have he (i : I) : m.right i.val ∈ unused e.embed := by
    rw [unused,Finset.mem_compl]
    intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h
    exact i.property ⟨z,hz⟩
  have hc : Fintype.card I ≤ (unused e.embed).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun i : I => (⟨m.right i.val,he i⟩ : ↥(unused e.embed))) ?_
    exact fun _ _ h => Subtype.ext (m.right.injective (congrArg Subtype.val h))
  have hi : (Fintype.card I : ℝ) + (m.retain e).size = m.size := by
    change (Fintype.card I : ℝ) + (Fintype.card {i : m.J // m.right i ∈ range e.embed} : ℝ) =
      Fintype.card m.J
    unfold I
    rw [← Nat.cast_add,Fintype.card_subtype_compl
      (fun i : m.J => m.right i ∈ range e.embed), Nat.sub_add_cancel]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  have h := (Nat.cast_le (α := ℝ)).mpr hc
  rw [unused_size] at h
  change _ ≤ Y.size - Z.size at h
  unfold defect
  linarith

end Coupling

theorem MeshCoupled.retain {d : ℕ} {X Y Z : ℝ → Spectrum} (hm : MeshCoupled d X Y)
    (he : ∀ᶠ h in 𝓝[>] (0 : ℝ), Nonempty (Retention (Y h) (Z h)))
    (hl : Tendsto (fun h => h^d * ((Y h).size - (Z h).size)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    MeshCoupled d X Z := by
  obtain ⟨M,K,hM,h⟩ := hm
  refine ⟨M,K,hM,fun η hη => ?_⟩
  filter_upwards [h _ (half_pos hη), (meshPoint_tendsto d).eventually he,
    (hl.comp (meshPoint_tendsto d)).eventually (gt_mem_nhds (half_pos hη)),
    (meshPoint_tendsto d).eventually self_mem_nhdsWithin] with x hx he' hl' ht
  obtain ⟨m,hc,hd,hs⟩ := hx
  obtain ⟨e⟩ := he'
  have hn := pow_nonneg (le_of_lt (show 0 < meshPoint d x from ht)) d
  refine ⟨m.retain e, m.retain_close e hc, ?_,
    (mul_le_mul_of_nonneg_left (m.retain_size e) hn).trans hs⟩
  apply (mul_le_mul_of_nonneg_left (m.retain_defect e) hn).trans
  rw [mul_add]
  exact (add_le_add hd (le_of_lt hl')).trans_eq (add_halves η)

theorem MeshCoupled.retain_weyl {d : ℕ} {X Y Z : ℝ → Spectrum} (hm : MeshCoupled d X Y)
    (he : ∀ᶠ h in 𝓝[>] (0 : ℝ), Nonempty (Retention (Y h) (Z h)))
    {w : ℝ} (hy : Weyl d Y w) (hz : Weyl d Z w) : MeshCoupled d X Z := by
  apply hm.retain he
  simpa only [sub_self,mul_sub] using hy.sub hz

end BerryTabor
