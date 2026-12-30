module

public import BerryTabor.RareCriticalLocal

@[expose] public section


/-!
# Finite smooth splitting along a closed locus

Each cutoff removes a piece of the current remainder. This keeps every
piece inside the initial support and leaves a remainder supported away
from the chosen closed locus.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section
namespace BerryTabor.LocalCut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem split {a : E → ℂ} {R : E → Prop} {O : E → Set E}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hr : IsClosed {x | R x}) (ho : ∀ x ∈ tsupport a, R x → O x ∈ 𝓝 x) :
    ∃ (n : ℕ) (y : Fin n → E) (b : Fin n → E → ℂ) (c : E → ℂ),
      (∀ i, y i ∈ tsupport a ∧ R (y i)) ∧
      (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        tsupport (b i) ⊆ O (y i) ∩ tsupport a) ∧
      ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ tsupport a ∧
      (∀ x ∈ tsupport c, ¬ R x) ∧ a = c + ∑ i, b i := by
  classical
  let K := tsupport a ∩ {x | R x}
  have hK : IsCompact K := (show IsCompact (tsupport a) from hc).inter_right hr
  choose χ hχ _ hχO he using fun i : K =>
    Critical.smooth_mask (isCompact_singleton (x := i.1)) (U := O i.1)
      (by simpa using ho i.1 i.2.1 i.2.2)
  let V (i : K) := interior {x | χ i x = 1}
  have hs : K ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (he ⟨x,hx⟩ x (mem_singleton x))⟩
  obtain ⟨s,hsub⟩ := hK.elim_finite_subcover V (fun _ => isOpen_interior) hs
  have split_fin (t : Finset K) :
      ∃ (n : ℕ) (y : Fin n → K) (b : Fin n → E → ℂ) (c : E → ℂ),
        (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
          tsupport (b i) ⊆ O (y i) ∩ tsupport a) ∧
        ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ tsupport a ∧
        (∀ i ∈ t, ∀ x ∈ V i, x ∉ tsupport c) ∧ a = c + ∑ i, b i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,Fin.elim0,Fin.elim0,a,fun i => Fin.elim0 i,
        ha,hc,Subset.rfl,by simp,by simp⟩
    | @insert j t _ ih =>
      obtain ⟨n,y,b,c,hb,hc',hcc,hci,hv,hform⟩ := ih
      let f (x : E) := χ j x • c x
      let g (x : E) := (1 - χ j x) • c x
      have hf : tsupport f ⊆ O j ∩ tsupport a :=
        subset_inter ((tsupport_smul_subset_left (χ j) c).trans (hχO j))
          ((tsupport_smul_subset_right (χ j) c).trans hci)
      have hg : tsupport g ⊆ tsupport c := tsupport_smul_subset_right (fun x => (1:ℝ) - χ j x) c
      have hgf : g + f = c := by
        funext x
        simp only [Pi.add_apply,g,f,← add_smul,sub_add_cancel,one_smul]
      refine ⟨n+1,Fin.cons j y,Fin.cons f b,g,?_,(contDiff_const (c := (1:ℝ)) |>.sub (hχ j)).smul hc',
        (hcc.smul_left (f := fun x => (1:ℝ) - χ j x)),hg.trans hci,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact ⟨(hχ j).smul hc',(hcc.smul_left (f := χ j)),hf⟩
        | succ i => simpa only [Fin.cons_succ] using hb i
      · intro i hi x hx
        rcases Finset.mem_insert.mp hi with rfl | hi
        · apply notMem_tsupport_iff_eventuallyEq.mpr
          filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
          change χ i z = 1 at hz
          simp [g,hz]
        exact fun h => hv i hi x hx (hg h)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,← add_assoc,hgf]
        exact hform
  obtain ⟨n,y,b,c,hb,hc',hcc,hci,hv,hform⟩ := split_fin s
  refine ⟨n,fun i => (y i).1,b,c,fun i => (y i).2,hb,hc',hcc,hci,?_,hform⟩
  intro x hx hrx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hsub ⟨hci hx,hrx⟩)
  exact hv i hi x hi' hx

end BerryTabor.LocalCut
