module

public import BerryTabor.RareWaveProduct

@[expose] public section


/-! # Finite supports and support independence in the Weyl product -/

open scoped Classical
noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Modes J E L} {s t u v : Finset L}

lemma directional_zero (v : E) : directional (0 : J → E → ℂ) v = 0 := by
  funext j x
  simp [directional,fderiv_zero]

lemma term_zero_left (g : J → E → ℂ) (k l : E) (i : ℕ) : term 0 g k l i = 0 := by
  have he : interaction i 0 g k l 0 = 0 := by
    induction i generalizing g with
    | zero => rw [interaction,convolution_zero,zero_mul]
    | succ i ih => rw [interaction,directional_zero,Pi.add_apply,ih,ih,add_zero]
  rw [term,he,smul_zero]

lemma term_zero_right (f : J → E → ℂ) (k l : E) (i : ℕ) : term f 0 k l i = 0 := by
  have he : interaction i f 0 k l 0 = 0 := by
    induction i generalizing f with
    | zero => rw [interaction,convolution_zero,mul_zero]
    | succ i ih => rw [interaction,directional_zero,Pi.add_apply,ih,ih,add_zero]
  rw [term,he,smul_zero]

omit [NormedSpace ℝ E] in
lemma spike_zero (k : L) : spike k (0 : J → E → ℂ) = 0 := by
  funext j x l
  simp [spike]

lemma productTerm_zero_left (s t : Finset L) (b : Modes J E L) (i : ℕ) :
    productTerm s t 0 b i = 0 := by
  simp [productTerm,mode_zero,term_zero_left,spike_zero]

lemma productTerm_zero_right (s t : Finset L) (a : Modes J E L) (i : ℕ) :
    productTerm s t a 0 i = 0 := by
  simp [productTerm,mode_zero,term_zero_right,spike_zero]

lemma productTerm_enlarge (hs : Supported a s) (ht : Supported b t)
    (hu : s ⊆ u) (hv : t ⊆ v) (i : ℕ) :
    productTerm s t a b i = productTerm u v a b i := by
  rw [productTerm,productTerm]
  refine Eq.trans (Finset.sum_subset hu ?_) ?_
  · intro k _ hk
    simp [hs k hk,term_zero_left,spike_zero]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_subset hv ?_
  intro l _ hl
  rw [ht l hl,term_zero_right,spike_zero]

lemma productTerm_independent (hs : Supported a s) (ht : Supported b t)
    (hu : Supported a u) (hv : Supported b v) :
    productTerm s t a b = productTerm u v a b := by
  funext i
  exact (productTerm_enlarge hs ht (u := s ∪ u) (v := t ∪ v)
    Finset.subset_union_left Finset.subset_union_left i).trans
    (productTerm_enlarge hu hv Finset.subset_union_right Finset.subset_union_right i).symm

lemma productTerm_supported (s t : Finset L) (a b : Modes J E L) (i : ℕ) :
    Supported (productTerm s t a b i) (Finset.image₂ (·+·) s t) := by
  intro k hk
  simp only [productTerm,mode_sum]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  rw [mode_spike,ite_eq_right (show k ≠ u+v from fun he =>
    hk (Finset.mem_image₂.mpr ⟨u,hu,v,hv,he.symm⟩))]

end BerryTabor.Toroidal
