module

public import BerryTabor.ConcentrationSplit

@[expose] public section


/-!
# Freezing all but one coordinate of a countable product

This version allows the support space to depend on the coordinate.
-/

noncomputable section

namespace BerryTabor.Probe

open Set MeasureTheory ProbabilityTheory

variable {V : ℕ → Type*} [∀ i, MeasurableSpace (V i)]

abbrev Remaining (V : ℕ → Type*) (i : ℕ) := ∀ j : ↥(({i} : Set ℕ)ᶜ), V j.val

def reassemble (i : ℕ) (z : Remaining V i) (x : V i) : ∀ j, V j :=
  fun j => if h : j = i then h.symm ▸ x else z ⟨j,h⟩

omit [∀ i, MeasurableSpace (V i)] in
@[simp] theorem reassemble_same (i : ℕ) (z : Remaining V i) (x : V i) :
    reassemble i z x i = x := by simp [reassemble]

omit [∀ i, MeasurableSpace (V i)] in
theorem reassemble_other {i j : ℕ} (h : j ≠ i) (z : Remaining V i) (x : V i) :
    reassemble i z x j = z ⟨j,h⟩ := by simp [reassemble,h]

theorem measurable_reassemble (i : ℕ) :
    Measurable (fun w : Remaining V i × V i => reassemble i w.1 w.2) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst j
    simp only [reassemble_same]
    exact measurable_snd
  · simp only [reassemble_other hj]
    exact (measurable_pi_apply _).comp measurable_fst

theorem ae_reassemble (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ℕ) {P : (∀ j, V j) → Prop} (hm : MeasurableSet {z | P z})
    (h : ∀ z, ∀ᵐ x ∂μ i, P (reassemble i z x)) :
    ∀ᵐ z ∂Measure.infinitePi μ, P z := by
  let R := ({i} : Set ℕ)ᶜ
  let ν : Measure (Remaining V i) := Measure.infinitePi (fun j : R => μ j.val)
  let f : (∀ j, V j) → Remaining V i := R.domRestrict
  let g : (∀ j, V j) → V i := Function.eval i
  have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hg : Measurable g := measurable_pi_apply i
  have hi : IndepFun f g (Measure.infinitePi μ) := by
    have hh := indep_restrictions μ (disjoint_compl_left (a := ({i} : Set ℕ)))
    exact hh.comp measurable_id (measurable_pi_apply (⟨i,rfl⟩ : ↥({i} : Set ℕ)))
  have hp : MeasurePreserving (fun z => (f z,g z)) (Measure.infinitePi μ) (ν.prod (μ i)) := by
    refine ⟨hf.prodMk hg,?_⟩
    rw [hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    unfold f g
    rw [Measure.infinitePi_map_restrict', (measurePreserving_eval_infinitePi μ i).map_eq]
  have he : ∀ᵐ w ∂ν.prod (μ i), P (reassemble i w.1 w.2) :=
    (Measure.ae_prod_iff_ae_ae (hm.preimage (measurable_reassemble i))).mpr (ae_of_all _ h)
  filter_upwards [hp.quasiMeasurePreserving.ae he] with z hz
  have hh : reassemble i (f z) (g z) = z := by
    funext j
    by_cases hj : j = i
    · subst j
      exact reassemble_same _ _ _
    · exact reassemble_other hj _ _
  exact hh ▸ (show P (reassemble i (f z) (g z)) from hz)

end BerryTabor.Probe

