module

public import BerryTabor.MovingLaw
public import BerryTabor.BatchCongruent

@[expose] public section


/-! # The measurable joint event for smoothly moving grids -/
noncomputable section
namespace BerryTabor.Batch.Moving
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (profile)

variable {m d n : ℕ} {Z : Type} [MeasurableSpace Z]

private theorem all_measurable {I : Sort*} [Countable I]
    {p : I → Z → Prop} (hp : ∀ i, MeasurableSet {ξ | p i ξ}) :
    MeasurableSet {ξ | ∀ i, p i ξ} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter hp

theorem measurable_event {F : Z → ℝ → Fin m → Point (n+2) → ℝ}
    (hm : ∀ h k, Measurable fun z : Z × Point (n+2) => F z.1 h k z.2)
    (hs : ∀ z, Smooth (F z))
    (hi : MeasurableSet {z | ∀ k, Cube.Increasing (F z 0 k)}) :
    MeasurableSet {z | Simultaneous (F z)} := by
  let T (a b : ℚ) (p : tests) (x : ShiftNodes (n+2) (m*(n+2))) (z : Z) :=
    ∫ e, physicalTest p.val (grid (F z) x.h x.u) (x.h^(n+2)) e ∂uniformBand a b
  let G := {z : Z | ∀ a b : ℚ, a < b → ∀ p : tests,
    Tendsto (fun x => T a b p x z) (shiftNodes (n+2) (m*(n+2)))
      (𝓝 (target (F z 0) p.val a b))}
  have hG : MeasurableSet G := by
    refine all_measurable fun a => all_measurable fun b => all_measurable fun hab =>
      all_measurable fun p => ?_
    have hT (x) : Measurable (T a b p x) :=
      average_measurable (H := fun z => F z x.h) (hm x.h) _ (by exact_mod_cast hab) _ _
    exact measurableSet_tendsto_fun (l := shiftNodes (n+2) (m*(n+2))) hT
      (target_measurable (H := fun z => F z 0) (hm 0) _ (by exact_mod_cast hab))

  convert hi.compl.union hG using 1
  ext z
  change ((∀ k, Cube.Increasing (F z 0 k)) → _) ↔ (¬(∀ k, Cube.Increasing (F z 0 k)) ∨ z ∈ G)
  rw [imp_iff_not_or]
  by_cases hp : ∀ k, Cube.Increasing (F z 0 k)
  · simp only [hp]
    rw [rational_sections_iff_mesh (boundedMass (F z)) (fullRounds (hs z))]
    simp only [G,mem_ofPred_eq,target_eq _ _ ((hs z).each 0) hp]
    rfl
  · exact iff_of_true (Or.inl hp) (Or.inl hp)

theorem Simultaneous.congr {F G : ℝ → Fin m → Point (n+2) → ℝ}
    (h : Simultaneous F) (hf : Smooth F) (hg : Smooth G)
    (he : ∀ t k, EqOn (F t k) (G t k) (core 0 1)) : Simultaneous G := by
  have hp : (fun k => profile (F 0 k)) = fun k => profile (G 0 k) := by
    funext k
    unfold profile
    exact congrArg Matching.projectionProfile (Measure.map_congr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => he 0 k hx))
  intro hi s
  have hs : ∀ k, Cube.Increasing (F 0 k) := by
    intro k x hx
    rw [partial_eq (hf.each _ k) (hg.each _ k) (he 0 k) hx]
    exact hi k x hx
  have ht := h hs s
  have hh (t) (u) : grid F t u = grid G t u := grid_eq (he t) _ _
  simp_rw [hh,hp] at ht
  exact ht

end BerryTabor.Batch.Moving

