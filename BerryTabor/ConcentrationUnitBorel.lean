module

public import BerryTabor.ConcentrationShiftNodes
public import BerryTabor.ConcentrationPrevalence
public import BerryTabor.MatchingUnitObservable
public import BerryTabor.CubeLaw

@[expose] public section


/-!
# Borel prevalence for the positive derivative cone

The event is formulated directly on the space of smooth principal symbols.
The countable observations on the mesh determine this event even though it
quantifies over arbitrary paths of shifts and every compactly supported test.
Each neighborhood of zero admits a single compactly supported probability
that works for every fixed translated background.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point core)
open Rare.Box.UnitGrid (spectrum profile boundedMass roundsTo observable
  observable_eq observable_measurable)

variable {d n : ℕ}

def translate (H V : Variation (Point d)) : Variation (Point d) :=
  ⟨H.val + V.val, H.smooth.add V.smooth⟩

theorem variation_joint (d : ℕ) : Joint (fun H : Variation (Point d) => H.val) := by
  intro k
  have hc : Continuous (Variation.jets (E := Point d)) := continuous_induced_dom
  exact (((continuous_apply k).comp hc).comp continuous_fst).eval continuous_snd

theorem translate_continuous (H : Variation (Point d)) : Continuous (translate H) := by
  have hc : Joint (fun _ : Variation (Point d) => H.val) :=
    fun k => (H.smooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd
  have hj := hc.add (variation_joint d) (fun _ => H.smooth) (fun V => V.smooth)
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hj k

theorem increasing_open (d : ℕ) :
    IsOpen {H : Variation (Point d) | Increasing H.val} := by
  apply isOpen_iff_mem_nhds.mpr
  intro H hh
  obtain ⟨m,hm,V,hV,_,he⟩ := uniform_lower (fun H : Variation (Point d) => H.smooth)
    (variation_joint d) hh
  exact mem_of_superset hV (fun F hF x hx => hm.trans_le (he F hF x hx))

theorem average_measurable (p : Test) {a b : ℝ} (hab : a < b)
    (h : ℝ) (u : Shift d) :
    Measurable (fun H : Variation (Point d) => ∫ x,
      physicalTest p (spectrum H.val h u) (h^d) x ∂uniformBand a b) := by
  have : IsProbabilityMeasure (uniformBand a b) := (Band.physical hab).prob
  let I := ↥(Rare.Box.UnitGrid.all h u)
  let lev (H : Variation (Point d)) (i : I) := H.val (Rare.Box.UnitGrid.point h u i.val)
  have he (i : I) : Measurable (fun z : Variation (Point d) × ℝ => lev z.1 i) :=
    (variation_joint d).continuous.measurable.comp (measurable_fst.prodMk measurable_const)
  have hf : Measurable (fun z : Variation (Point d) × ℝ =>
      ∏ i : I, p.factor ((lev z.1 i - z.2) / h^d)) := by
    apply Finset.measurable_prod
    intro i _
    exact p.factor_cont.measurable.comp (((he i).sub measurable_snd).div_const _)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := uniformBand a b)).measurable

def rationalEvent (d : ℕ) : Set (Variation (Point d)) :=
  {H | Increasing H.val → ∀ s : ℝ → Shift d,
    RationalLaw d (fun h => spectrum H.val h (s h)) (profile H.val)}

private theorem all_measurable {Ω : Type*} [MeasurableSpace Ω] {I : Sort*} [Countable I]
    {p : I → Ω → Prop} (hp : ∀ i, MeasurableSet {ξ | p i ξ}) :
    MeasurableSet {ξ | ∀ i, p i ξ} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter hp

theorem rationalEvent_measurable (n : ℕ) : MeasurableSet (rationalEvent (n+2)) := by
  let T (a b : ℚ) (p : tests) (x : ShiftNodes (n+2) (n+2)) (H : Variation (Point (n+2))) :=
    ∫ e, physicalTest p.val (spectrum H.val x.h x.u) (x.h^(n+2)) e ∂uniformBand a b
  let G := {H : Variation (Point (n+2)) | ∀ a b : ℚ, a < b → ∀ p : tests,
    Tendsto (fun x => T a b p x H) (shiftNodes (n+2) (n+2))
      (𝓝 (observable H.val p.val a b))}
  have hG : MeasurableSet G := by
    refine all_measurable fun a => all_measurable fun b => all_measurable fun hab =>
      all_measurable fun p => ?_
    have hT (x) : Measurable (T a b p x) :=
      average_measurable _ (by exact_mod_cast hab) _ _
    have hf := observable_measurable (H := fun H : Variation (Point (n+2)) => H.val)
      (variation_joint (n+2)).continuous.measurable p.val a b
    exact measurableSet_tendsto_fun (l := shiftNodes (n+2) (n+2)) hT hf
  convert (increasing_open (n+2)).measurableSet.compl.union hG using 1
  ext H
  change (Increasing H.val → _) ↔ (¬Increasing H.val ∨ H ∈ G)
  rw [imp_iff_not_or]
  by_cases hp : Increasing H.val
  · simp only [hp,not_true_eq_false,false_or]
    rw [rational_sections_iff_mesh (boundedMass H.val) (roundsTo (H.smooth.of_le (by simp)))]
    simp only [G,mem_ofPred_eq,observable_eq (project H.smooth hp)]
    rfl
  · exact iff_of_true (Or.inl hp) (Or.inl hp)

theorem prevalent_rational (n : ℕ) :
    Prevalent translate (· ∈ rationalEvent (n+2)) := by
  refine ⟨_, rationalEvent_measurable n, fun _ h => h, ?_⟩
  intro U hU
  obtain ⟨N,hN⟩ := (atlas (n+2)).probe_small hU
  let f := (atlas (n+2)).probe N
  have hf : Continuous f := (atlas (n+2)).probe_continuous N
  have hc := isCompact_range hf
  refine ⟨(probability (n+2)).map f, range f, hc, hN, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hc.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro H
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | translate H v ∈ rationalEvent (n+2)} from
      (translate_continuous H).measurable (rationalEvent_measurable n))]
  exact rational_ae H.val N H.smooth

end BerryTabor.Cube

