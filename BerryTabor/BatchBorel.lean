module

public import BerryTabor.BatchLaw
public import BerryTabor.ConcentrationUnitBorel

@[expose] public section


/-! # A Borel event for the finite superposition of box spectra -/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology Matching
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (profile spectrum)

variable {m d n : ℕ} {Z : Type} [MeasurableSpace Z]

def target (H : Fin m → Point d → ℝ) (p : Test) (a b : ℝ) :=
  ∫ x, Real.exp (-(p.mass * ∑ k, densityValue ((volume.restrict (core 0 1)).map (H k)) x))
    ∂uniformBand a b

variable {H : Z → Fin m → Point d → ℝ}
    (hm : ∀ k, Measurable fun z : Z × Point d => H z.1 k z.2)
    (p : Test) {a b : ℝ}

include hm in
lemma target_measurable (hab : a < b) : Measurable fun z => target (H z) p a b := by
  have : IsProbabilityMeasure (uniformBand a b) := (Band.physical hab).prob
  have hh (k : Fin m) := measurable_densityValue_map (H := fun z => H z k)
    (volume.restrict (core 0 1)) (hm k)
  have he := Finset.measurable_fun_sum Finset.univ fun k _ => hh k
  have hi := (Real.continuous_exp.measurable.comp (he.const_mul p.mass).neg).stronglyMeasurable
  exact (hi.integral_prod_right' (ν := uniformBand a b)).measurable

lemma target_eq (F : Fin m → Point (n+2) → ℝ) (hs : ∀ k, ContDiff ℝ ∞ (F k))
    (hp : ∀ k, Cube.Increasing (F k)) (a b : ℝ) :
    target F p a b = ∫ x, (density (fun k => profile (F k))).laplace p x ∂uniformBand a b := by
  by_cases hab : a ≤ b
  · have he := ae_all_iff.mpr (fun k => densityValue_eq _ (Cube.project (hs k) (hp k)) hab)
    apply integral_congr_ae
    have ha : uniformBand a b ≪ volume.restrict (Icc a b) := Measure.smul_absolutelyContinuous
    filter_upwards [ha.ae_le he] with x hx
    simp_rw [hx]
    rfl
  · simp [target,uniformBand,Icc_eq_empty_of_lt (lt_of_not_ge hab)]


include hm in
lemma average_measurable (hab : a < b) (h : ℝ) (u : Shift (m*d)) :
    Measurable (fun z => ∫ e, physicalTest p (grid (H z) h u) (h^d) e ∂uniformBand a b) := by
  have : IsProbabilityMeasure (uniformBand a b) := (Band.physical hab).prob
  let I := Σ k : Fin m, ↥(Rare.Box.UnitGrid.all h (shift u k))
  let lev (z : Z) (i : I) := H z i.1 (Rare.Box.UnitGrid.point h (shift u i.1) i.2.val)
  have he (i : I) : Measurable (fun w : Z × ℝ => lev w.1 i) :=
    (hm i.1).comp (measurable_fst.prodMk measurable_const)
  have hf : Measurable (fun w : Z × ℝ => ∏ i : I, p.factor ((lev w.1 i - w.2) / h^d)) := by
    apply Finset.measurable_prod
    intro i _
    exact p.factor_cont.measurable.comp (((he i).sub measurable_snd).div_const _)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := uniformBand a b)).measurable

private theorem all_measurable {I : Sort*} [Countable I]
    {p : I → Z → Prop} (hp : ∀ i, MeasurableSet {ξ | p i ξ}) :
    MeasurableSet {ξ | ∀ i, p i ξ} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter hp


theorem measurable_event {F : Z → Fin m → Point (n+2) → ℝ}
    (hm : ∀ k, Measurable fun z : Z × Point (n+2) => F z.1 k z.2)
    (hs : ∀ z k, ContDiff ℝ ∞ (F z k))
    (hi : MeasurableSet {z | ∀ k, Cube.Increasing (F z k)}) :
    MeasurableSet {z | Simultaneous (F z)} := by
  let T (a b : ℚ) (p : tests) (x : ShiftNodes (n+2) (m*(n+2))) (z : Z) :=
    ∫ e, physicalTest p.val (grid (F z) x.h x.u) (x.h^(n+2)) e ∂uniformBand a b
  let G := {z : Z | ∀ a b : ℚ, a < b → ∀ p : tests,
    Tendsto (fun x => T a b p x z) (shiftNodes (n+2) (m*(n+2)))
      (𝓝 (target (F z) p.val a b))}
  have hG : MeasurableSet G := by
    refine all_measurable fun a => all_measurable fun b => all_measurable fun hab =>
      all_measurable fun p => ?_
    have hT (x) : Measurable (T a b p x) :=
      average_measurable hm _ (by exact_mod_cast hab) _ _
    exact measurableSet_tendsto_fun (l := shiftNodes (n+2) (m*(n+2))) hT
      (target_measurable hm _ (by exact_mod_cast hab))
  convert hi.compl.union hG using 1
  ext z
  change ((∀ k, Cube.Increasing (F z k)) → _) ↔ (¬(∀ k, Cube.Increasing (F z k)) ∨ z ∈ G)
  rw [imp_iff_not_or]
  by_cases hp : ∀ k, Cube.Increasing (F z k)
  · simp only [hp]
    rw [rational_sections_iff_mesh (boundedMass (F z)) (fullRounds (hs z))]
    simp only [G,mem_ofPred_eq,target_eq _ _ (hs z) hp]
    rfl
  · exact iff_of_true (Or.inl hp) (Or.inl hp)

end BerryTabor.Batch

