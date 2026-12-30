module

public import BerryTabor.Multiply
public import BerryTabor.ConcentrationCompact
public import BerryTabor.ConcentrationFrame
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section


/-! # Localizing a finite family of independently sampled variations

The auxiliary action cubes are disjoint closed sets. Smooth functions
separating these sets let us vary the symbol of each cube independently
inside the same space of smooth functions.
-/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)

abbrev FunctionSpace (d : ℕ) := Variation (Point d)

variable {m d : ℕ} (F : Fin m → Frame d) {L : ℝ}

theorem separate (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) :
    ∃ c : Fin m → FunctionSpace d, ∀ i j x, x ∈ core (F j).lo L →
      (c i).val x = if i = j then 1 else 0 := by
  have he (i : Fin m) : ∃ c : FunctionSpace d, ∀ j x, x ∈ core (F j).lo L →
      c.val x = if i = j then 1 else 0 := by
    let S := ⋃ j ∈ ({i} : Set (Fin m))ᶜ, core (F j).lo L
    have hc : IsClosed S := (Set.toFinite _).isClosed_biUnion (fun _ _ => isClosed_Icc)
    have hdis : Disjoint S (core (F i).lo L) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      exact Set.disjoint_left.mp (hd (show j ≠ i from hj)) hx hy
    obtain ⟨f,hf,_,h₀,h₁⟩ :=
      exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) hc isClosed_Icc hdis
    refine ⟨⟨f,hf⟩,fun j x hx => ?_⟩
    split
    · subst j
      exact (h₁ x).mp hx
    · rename_i hne
      exact (h₀ x).mp (mem_iUnion₂.mpr ⟨j,Ne.symm hne,hx⟩)
  exact Classical.skolem.mp he


def addAll (v : Fin m → FunctionSpace d) : FunctionSpace d where
  val := ∑ k, (v k).val
  smooth := by
    rw [show (∑ k, (v k).val) = (fun x => ∑ k, (v k).val x) from by ext; simp]
    exact ContDiff.sum (f := fun k => (v k).val) fun k _ => (v k).smooth

lemma addAll_continuous : Continuous (addAll (m := m) (d := d)) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (Fin m → FunctionSpace d) × Point d =>
    iteratedFDeriv ℝ k (∑ i, (z.1 i).val) z.2
  have he (v : Fin m → FunctionSpace d) (x : Point d) :
      iteratedFDeriv ℝ k (∑ i, (v i).val) x = ∑ i, iteratedFDeriv ℝ k (v i).val x :=
    iteratedFDeriv_sum_apply (f := fun i => (v i).val) fun i _ =>
      (v i).smooth.contDiffAt.of_le (by simp)
  simp_rw [he]
  apply continuous_finsetSum
  intro i _
  have hc : Continuous fun z : (Fin m → FunctionSpace d) × Point d => (z.1 i,z.2) :=
    ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
  exact (Cube.variation_joint d k).comp hc

def extend (L : ℝ) (c v : Fin m → FunctionSpace d) :=
  addAll (fun i => Cube.mul (c i) ((F i).push L (v i)))

theorem extend_continuous (L : ℝ) (c : Fin m → FunctionSpace d) :
    Continuous (extend F L c) :=
  addAll_continuous.comp (continuous_pi fun i =>
    (Cube.mul_continuous (c i)).comp (((F i).push_continuous L).comp (continuous_apply i)))


lemma extend_zero (c : Fin m → FunctionSpace d) : extend F L c 0 = 0 := by
  apply Cube.variation_eq
  ext x
  change (∑ i, (Cube.mul (c i) ((F i).push L 0)).val) x = 0
  simp only [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact mul_zero _

lemma extend_identity (hL : 0 < L) {c : Fin m → FunctionSpace d}
    (hc : ∀ i j x, x ∈ core (F j).lo L → (c i).val x = if i = j then 1 else 0)
    (v : Fin m → FunctionSpace d) (j : Fin m) {y : Point d} (hy : y ∈ core 0 1) :
    (extend F L c v).val ((F j).chart L y) = (v j).val y := by
  let x := (F j).chart L y
  have hx : x ∈ core (F j).lo L := (F j).chart_inside hL hy
  change (∑ i, (Cube.mul (c i) ((F i).push L (v i))).val) x = _
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · change (c j).val x * (v j).val ((F j).locate L ((F j).chart L y)) = _
    rw [hc _ _ _ hx,ite_eq_left rfl,one_mul,(F j).locate_chart hL]
  · intro i _ hne
    change (c i).val x * _ = 0
    rw [hc _ _ _ hx,ite_eq_right hne,zero_mul]
  · simp

end BerryTabor.Batch

