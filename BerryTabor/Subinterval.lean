module

public import BerryTabor.MatchingWavePhysical
public import BerryTabor.RarePhase

@[expose] public section


/-! # Restricting energy labels and the origin independently -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open scoped ENNReal Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H F : ℝ → ℝ}
    {a b c e u v : ℝ} {Y : ℝ → Spectrum} {d : ℕ}

namespace Spectrum

def portion (P : Spectrum) (I : Set ℝ) : Spectrum :=
  ⟨{i : P.Label // P.level i ∈ I},inferInstance,fun i => P.level i.val⟩

lemma portion_count (P : Spectrum) (I : Set ℝ) {r : ℝ} (hr : r ∈ I) :
    (P.portion I).multiplicity r = P.multiplicity r := by
  let e : {i : (P.portion I).Label // (P.portion I).level i = r} ≃
      {i : P.Label // P.level i = r} :=
    ⟨fun i => ⟨i.val.val,i.property⟩,
      fun i => ⟨⟨i.val,i.property.symm ▸ hr⟩,i.property⟩,
      fun i => rfl,fun i => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_subtype] at he
  exact he

theorem portion_read {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {T : G →ₗ.[ℂ] G} {P : Spectrum} {I J : Set ℝ}
    (h : Enumerates T I P) (hs : J ⊆ I) :
    Enumerates T J (P.portion J) := by
  refine ⟨fun i => i.property, fun r hr => ?_⟩
  rw [portion_count _ _ hr]
  exact h.2 r (hs hr)


theorem portion_test (P : Spectrum) (I : Set ℝ) (p : Test) (F : ℝ → ℝ) (ε u : ℝ)
    (h : ∀ i, P.level i ∉ I → p.factor ((F (P.level i)-u)/ε) = 1) :
    unfoldedTest p (P.portion I) F ε u = unfoldedTest p P F ε u := by
  let f (i : P.Label) := p.factor ((F (P.level i)-u)/ε)
  let t (i : P.Label) := P.level i ∈ I
  change (∏ i : Subtype t, f i.val) = ∏ i, f i
  rw [← Fintype.prod_subtype_mul_prod_subtype t f]
  rw [Finset.prod_eq_one (s := Finset.univ) (f := fun i : {i // ¬ t i} => f i.val)
    (fun i _ => h _ i.property),mul_one]

end Spectrum

/-- Uniform in the unscaled Weyl subinterval. Division by ε also scales the origin. -/
def intervalLaw (F : ℝ → ℝ) (hu : u < v) (P : Spectrum) (ε : ℝ) :
    ProbabilityMeasure Counting :=
  ProbabilityMeasure.map (⟨uniformBand u v,(Band.physical hu).prob⟩ : ProbabilityMeasure ℝ)
    (Counting.translate P F ε)


theorem interval_functional (F : ℝ → ℝ) (hu : u < v) (P : Spectrum) (ε : ℝ) (p : Test) :
    Counting.W (intervalLaw F hu P ε) (Counting.coord p) =
      ∫ y, unfoldedTest p P F ε y ∂uniformBand u v := by
  let L : ProbabilityMeasure ℝ := ⟨uniformBand u v,(Band.physical hu).prob⟩
  change (∫ m, m.lap p ∂(L.map (Counting.translate P F ε) : Measure Counting)) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (Counting.continuous_translate P F ε).measurable.aemeasurable
    (Counting.continuous_lap p).aestronglyMeasurable]
  simp_rw [Counting.translate_lap]
  rfl

end BerryTabor
