module

public import BerryTabor.Core
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! # Locally finite counting measures on the line and their vague topology -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- A list of atoms can repeat a location. Labels are forgotten by taking
the sum of Dirac measures. -/
abbrev LocallyFinite {I : Type} (x : I → ℝ) : Prop :=
  ∀ R : ℝ, ∃ s : Finset I, ∀ i ∉ s, R < |x i|

structure Counting where
  μ : Measure ℝ
  atoms : ∃ (I : Type) (_ : Countable I) (x : I → ℝ), LocallyFinite x ∧
    μ = Measure.sum (fun i => Measure.dirac (x i))

namespace Counting

def ofPoints {I : Type} [Countable I] (x : I → ℝ) (hx : LocallyFinite x) : Counting :=
  ⟨_, I, inferInstance, x, hx, rfl⟩

instance locallyFinite (m : Counting) : IsLocallyFiniteMeasure m.μ := by
  constructor
  intro a
  obtain ⟨I,_,x,hx,he⟩ := m.atoms
  obtain ⟨s,hs⟩ := hx (|a|+1)
  refine ⟨Ioo (a-1) (a+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  rw [he, Measure.sum_apply _ measurableSet_Ioo]
  have h0 (i : I) (hi : i ∉ s) : Measure.dirac (x i) (Ioo (a-1) (a+1)) = 0 := by
    have hh : x i ∉ Ioo (a-1) (a+1) := by
      intro hz
      exact (hs i hi).not_ge (abs_le.mpr ⟨by linarith [hz.1, neg_le_abs a],
        by linarith [hz.2, le_abs_self a]⟩)
    simp [hh]
  rw [tsum_eq_sum h0]
  exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _

abbrev Cube := Test → unitInterval

def eval (m : Counting) (p : Test) : ℝ := ∫ x, p.f x ∂m.μ

def lap (m : Counting) (p : Test) : ℝ := Real.exp (-m.eval p)

def embed (m : Counting) : Cube := fun p => ⟨m.lap p, (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg p.nonneg))⟩

instance : TopologicalSpace Counting := TopologicalSpace.induced embed inferInstance
instance : MeasurableSpace Counting := borel Counting
instance : BorelSpace Counting := ⟨rfl⟩

theorem inducing : IsInducing embed := ⟨rfl⟩

lemma continuous_lap (p : Test) : Continuous (fun m => lap m p) :=
  continuous_subtype_val.comp ((continuous_apply p).comp inducing.continuous)

lemma continuous_eval (p : Test) : Continuous (fun m => eval m p) := by
  have hh := ((continuous_lap p).log fun m => (Real.exp_pos _).ne').neg
  exact hh.congr fun x => by simp [lap]

lemma continuous_iff_lap {Z : Type*} [TopologicalSpace Z] {g : Z → Counting} :
    Continuous g ↔ ∀ p : Test, Continuous (fun z => (g z).lap p) := by
  refine ⟨fun hg p => (continuous_lap p).comp hg, fun hg => ?_⟩
  exact inducing.continuous_iff.mpr (continuous_pi fun p =>
    (hg p).subtype_mk fun z => ((g z).embed p).property)


/-- The topology just defined is the initial one for integration
against *all* real continuous compactly supported functions. -/
theorem continuous_iff_vague {Z : Type*} [TopologicalSpace Z] {g : Z → Counting} :
    Continuous g ↔ ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Continuous (fun z => ∫ x, f x ∂(g z).μ) := by
  refine ⟨fun hg f hf hc => ?_, fun h => continuous_iff_lap.mpr fun p =>
    (h p.f p.cont p.compact).neg.rexp⟩
  let a : Test := ⟨fun x => max (f x) 0, hf.max continuous_const, fun _ => le_max_right _ _,
    hc.mono fun x hx => by
      simp only [Function.mem_support] at *
      contrapose! hx
      simp [hx]⟩
  let b : Test := ⟨fun x => max (-f x) 0, hf.neg.max continuous_const, fun _ => le_max_right _ _,
    hc.mono fun x hx => by
      simp only [Function.mem_support] at *
      contrapose! hx
      simp [hx]⟩
  have he : f = fun x => a.f x - b.f x := by
    funext x
    dsimp [a,b]
    rcases le_total 0 (f x) with h | h <;> grind
  have hi (p : Test) (z : Z) := p.cont.integrable_of_hasCompactSupport
    (μ := (g z).μ) p.compact
  simp_rw [he, fun z => integral_sub (hi a z) (hi b z)]
  exact ((continuous_eval a).comp hg).sub ((continuous_eval b).comp hg)

lemma eval_points {I : Type} [Countable I] (x : I → ℝ) (hx : LocallyFinite x) (p : Test) :
    (ofPoints x hx).eval p = ∑' i, p.f (x i) := by
  have hi := p.cont.integrable_of_hasCompactSupport (μ := (ofPoints x hx).μ) p.compact
  change (∫ y, p.f y ∂Measure.sum (fun i => Measure.dirac (x i))) = _
  rw [integral_sum_measure (μ := fun i => Measure.dirac (x i)) hi]
  simp only [integral_dirac]

def translate (s : Spectrum) (F : ℝ → ℝ) (ε u : ℝ) : Counting :=
  ofPoints (fun i => (F (s.level i) - u) / ε)
    (fun _ => ⟨Finset.univ, fun _ h => (h (Finset.mem_univ _)).elim⟩)

theorem translate_lap (s : Spectrum) (F : ℝ → ℝ) (ε u : ℝ) (p : Test) :
    (translate s F ε u).lap p = unfoldedTest p s F ε u := by
  rw [lap, translate, eval_points, tsum_fintype, unfoldedTest_eq_exp]
  simp only [sub_div]

theorem continuous_translate (s : Spectrum) (F : ℝ → ℝ) (ε : ℝ) :
    Continuous (translate s F ε) :=
  continuous_iff_lap.mpr fun p => by simp_rw [translate_lap]; exact unfoldedTest_cont _ _ _ _

end Counting
end BerryTabor
