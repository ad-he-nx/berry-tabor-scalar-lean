module

public import BerryTabor.JetCompression
public import BerryTabor.ParametricChecks

@[expose] public section


/-! # Smooth lower order prescriptions from physical symbol jets -/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Canonical Canonical.Transport Canonical.Transport.Test
open Stationary MeasureTheory Set Topology Filter IntegralActions Toroidal UnitAddTorus Symbol
open scoped Distributions ContDiff
open Rare.Box (Label)

variable {d n : ℕ} {R : TopologicalSpace.Compacts (Left.Data d)} {h : ℝ}
variable {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {tube : Set (Space d) → Set X}
    (F : ProductPatch B P S O tube)

open Angular Parametric
variable {k : ℕ} {a : Input d k → Symbols F.count R}


def gramRule (ho : IsOpen O) : OpenPrescription O 0 :=
  (fixed ho F.physical.gram.symbol
    (F.physical.gram.mixed F.input_limited F.input_limited).nice).rule

def energyRule (ho : IsOpen O) (ha : TestSpace.Smooth a) : OpenPrescription O k where
  opened := ho
  lowerOrder i := if 0 < i ∧ i < order d then
    fun v => realSeries (F.response (a v) i () v.1) else 0
  smooth i := by
    have := Angular.finite_input d k
    split
    · rename_i h
      exact (F.response_smooth (i := i) (by unfold forwardOrder; omega) ha
        contDiff_fst).contDiffOn
    exact contDiffOn_const

theorem recover {p : OpenPrescription O k} {i : ℕ} (hi : 0 < i)
    {x : Space d} {c : Modes Unit (Space d) (lattice d)} (hc : RapidModes c)
    (hu : RapidModes.Uniform c) (hh : Toroidal.adj c = c)
    (he : p.lowerOrder i (jet k (fun _ => H) () x) = realSeries (c () x)) :
    modes (rawAmplitude p H H i) () x = c () x := by
  have hr := congrFun (congrFun (reconstruction hc hu hh) ()) x
  funext j
  have hs := congrFun hr j
  rw [modes_apply] at hs ⊢
  simp only [rawAmplitude,ite_eq_right hi.ne',he]
  exact hs

theorem checks_jet (ho : IsOpen O) (ha : TestSpace.Smooth a)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h))
    (hu : ∀ x ∈ F.D, F.physical.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (ht : F.principal H) (hl : F.modelSpan)
    {b : Symbols F.count R} (hb : ∀ i, part i b = (F.localRule i).b)
    (hf : ∀ x ∈ F.D, F.FlatAt (a (jet k (fun _ => H) () x) - b) x) :
    F.physical.Checks H (F.gramRule ho) (F.energyRule ho ha) := by
  have ht' := F.leading ht (F.normalized_of_unit hl hu)
  have hg := F.physical.gram.mixed F.input_limited F.input_limited
  have hc := F.physical.energy.mixed F.input_limited F.output_limited
  have hm := mixed_means_of_sample hg hc (F.physical.square.mixed F.output_limited F.output_limited)
    F.opened hu (F.span_transfer hl)
  refine ⟨hu,?_,?_,hm⟩
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
      exact hu y hy
    exact Eventually.of_forall fun _ =>
      ((fixed ho _ hg.nice).recovers 1 (Nat.pos_of_ne_zero hz) hi
        (hg.nice i) (hg.uniform i) (adj_gram F i) rfl).symm
  · intro x hx i hi
    filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
    by_cases hz : i = 0
    · subst i
      exact (F.physical.leading_of_samples ht' hy).2
    have hpos := Nat.pos_of_ne_zero hz
    symm
    refine recover hpos (hc.nice i) (hc.uniform i) (adj_energy F hp i) ?_
    have he := F.response_equal (hf y hy) (i := i) (by unfold forwardOrder; omega)
    rw [F.response_energy b hb] at he
    simp only [energyRule,ite_eq_left (And.intro hpos hi)]
    exact congrArg realSeries he

end BerryTabor.Polar.ProductPatch
