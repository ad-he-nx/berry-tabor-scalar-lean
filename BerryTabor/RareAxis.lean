module

public import BerryTabor.RareTilingLimit

@[expose] public section


/-!
# Longitudinal action coordinate as an independent volume variable

Product Lebesgue measure on an action cube splits into the longitudinal
interval and the transverse cube. The coefficient law is carried along.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box

variable {d : ℕ}

def tail (x : Point (d+1)) : Point d := fun k => x k.succ

def assemble (u : ℝ) (y : Point d) : Point (d+1) :=
  Fin.cons (α := fun _ => ℝ) u y

lemma assemble_head (u : ℝ) (y : Point d) : assemble u y 0 = u := rfl
lemma assemble_tail (u : ℝ) (y : Point d) (k : Fin d) : assemble u y k.succ = y k := rfl

lemma assemble_core (a : Point (d+1)) (r : ℝ) (u : ℝ) (y : Point d) :
    assemble u y ∈ core a r ↔ u ∈ Icc (a 0) (a 0+r) ∧ y ∈ core (tail a) r := by
  constructor
  · intro h
    exact ⟨⟨h.1 0,h.2 0⟩,fun i => h.1 i.succ,fun i => h.2 i.succ⟩
  · rintro ⟨hu,hy⟩
    constructor <;> intro k <;> cases k using Fin.cases
    · exact hu.1
    · exact hy.1 _
    · exact hu.2
    · exact hy.2 _

theorem assemble_volume :
    MeasurePreserving (fun p : ℝ × Point d => assemble p.1 p.2)
      (volume.prod volume) volume := by
  have he : (fun p : ℝ × Point d => assemble p.1 p.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm := by
    funext p
    ext k
    cases k using Fin.cases with
    | zero => simp [assemble]
    | succ i =>
      change p.2 i = Fin.insertNth (α := fun _ => ℝ) (0 : Fin (d+1)) p.1 p.2 i.succ
      rw [← Fin.zero_succAbove i, Fin.insertNth_apply_succAbove]
  rw [he]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm

theorem assemble_restricted (a : Point (d+1)) (r : ℝ) :
    MeasurePreserving (fun p : ℝ × Point d => assemble p.1 p.2)
      ((volume.restrict (Icc (a 0) (a 0+r))).prod (volume.restrict (core (tail a) r)))
      (volume.restrict (core a r)) := by
  have hd : (fun p : ℝ × Point d => assemble p.1 p.2) ⁻¹' core a r =
      Icc (a 0) (a 0+r) ×ˢ core (tail a) r := by
    ext p
    exact assemble_core a r p.1 p.2
  rw [Measure.prod_restrict, ← hd]
  exact assemble_volume.restrict_preimage measurableSet_Icc

variable {U : Type*} [MeasurableSpace U] (P : Measure U) [IsProbabilityMeasure P]

def transverse (a : Point (d+1)) (r : ℝ) :=
  (volume.restrict (core (tail a) r)).prod P

instance finite_transverse (a : Point (d+1)) (r : ℝ) : IsFiniteMeasure (transverse P a r) := by
  constructor
  rw [transverse, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, mul_one]
  exact core_finite _ _

lemma transverse_size (a : Point (d+1)) {r : ℝ} (hr : 0 ≤ r) :
    (transverse P a r).real univ = r^d := by
  rw [Measure.real_def,transverse, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,
    mul_one]
  exact core_volume _ hr

def action (p : (Point d × U) × ℝ) : Point (d+1) × U :=
  (assemble p.2 p.1.1,p.1.2)

theorem action_preserving (a : Point (d+1)) (r : ℝ) :
    MeasurePreserving action
      (((transverse P a r).prod volume).restrict
        {p : (Point d × U) × ℝ | p.2 ∈ Icc (a 0) (a 0+r)})
      ((volume.restrict (core a r)).prod P) := by
  let μ : Measure ℝ := volume.restrict (Icc (a 0) (a 0+r))
  let ν := volume.restrict (core (tail a) r)
  have he : ((transverse P a r).prod volume).restrict
      {p : (Point d × U) × ℝ | p.2 ∈ Icc (a 0) (a 0+r)} =
      (transverse P a r).prod μ := by
    have hd : {p : (Point d × U) × ℝ | p.2 ∈ Icc (a 0) (a 0+r)} =
        univ ×ˢ Icc (a 0) (a 0+r) := by ext; simp
    rw [hd,← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  exact ((assemble_restricted a r).prod (MeasurePreserving.id P)).comp
    ((measurePreserving_prodAssoc μ ν P).symm.comp Measure.measurePreserving_swap)

end BerryTabor.Rare.Box
