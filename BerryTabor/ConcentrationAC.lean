module

public import BerryTabor.ConcentrationFreeze
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


/-!
# Absolute continuity and transverse lines

The initial coefficient vector has an absolutely continuous law in real
coordinates. A Borel property which fails on at most finitely many points
of each line parallel to one fixed direction therefore holds almost surely.
Translation invariance and Fubini avoid any choice of transversal.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Probe

theorem finite_product_ac {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  classical
  let : Encodable ι := Fintype.toEncodable _
  have ht (l : List ι) : Measure.tprod l μ ≪ Measure.tprod l ν := by
    induction l with
    | nil => exact Measure.AbsolutelyContinuous.rfl
    | cons i l ih =>
      rw [Measure.tprod_cons,Measure.tprod_cons]
      exact (h i).prod ih
  rw [← Measure.pi'_eq_pi,← Measure.pi'_eq_pi,Measure.pi',Measure.pi']
  refine (ht _).map ?_
  rw [← MeasurableEquiv.piMeasurableEquivTProd_symm_apply]
  · exact MeasurableEquiv.measurable _
  · exact Encodable.sortedUniv_nodup _

variable {d : ℕ}

abbrev Parameters (d : ℕ) := Axis d → ℝ
def vec (v : CoeffVector d) : Parameters d := fun s => (v s : ℝ)

theorem vec_continuous : Continuous (vec (d := d)) := by unfold vec; fun_prop

theorem vec_ac : (vectorLaw d).map vec ≪ volume := by
  have : SigmaFinite (coeffLaw.map Subtype.val) := by rw [coeffLaw_map]; infer_instance
  unfold vec
  rw [vectorLaw,Measure.pi_map_pi (f := fun _ => Subtype.val)
    (fun _ => measurable_subtype_coe.aemeasurable),volume_pi]
  apply finite_product_ac
  intro i
  rw [coeffLaw_map]
  exact realLaw_ac

theorem ae_of_finite_lines {P : Parameters d → Prop} (hp : MeasurableSet {w | P w})
    (b : Parameters d) (hf : ∀ w, {t : ℝ | ¬ P (w + t • b)}.Finite) :
    ∀ᵐ v ∂vectorLaw d, P (vec v) := by
  have hm : Measurable (fun z : Parameters d × ℝ => z.1 + z.2 • b) := by fun_prop
  have ha : ∀ᵐ w : Parameters d, ∀ᵐ t : ℝ, P (w + t • b) :=
    ae_of_all _ fun w => ae_iff.mpr ((hf w).measure_zero _)
  have he : ∀ᵐ t : ℝ, ∀ᵐ w : Parameters d, P (w + t • b) :=
    (Measure.ae_ae_comm (p := fun w t => P (w + t • b)) (hp.preimage hm)).mp ha
  obtain ⟨t,ht⟩ := he.exists
  have ht' : ∀ᵐ w ∂(volume : Measure (Parameters d)).map (fun w => w + t • b), P w :=
    (ae_map_iff (by fun_prop) hp).mpr ht
  rw [(measurePreserving_add_right volume (t • b)).map_eq] at ht'
  exact ae_of_ae_map vec_continuous.measurable.aemeasurable (vec_ac.ae_le ht')

theorem finite_singular_shifts (M : Matrix (Fin d) (Fin d) ℝ) :
    {t : ℝ | (M + Matrix.scalar _ t).det = 0}.Finite := by
  refine ((-M).charpoly.roots.toFinset.finite_toSet).subset ?_
  intro t ht
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots (-M).charpoly_monic.ne_zero,
    Polynomial.IsRoot,Matrix.eval_charpoly,sub_neg_eq_add,add_comm]
  exact ht

end BerryTabor.Probe
