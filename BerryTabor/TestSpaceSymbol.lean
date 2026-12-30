module

public import BerryTabor.TestSpaceMatrix
public import BerryTabor.ParametricSymbol

@[expose] public section


/-! # Smooth joint dependence of the reconstructed angular response -/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : TopologicalSpace.Compacts E}

open MeasureTheory IntegralActions Symbol Toroidal Angular Polar
variable {d n i : ℕ} {θ : Offset d}
    {Q : 𝓓_{K}(E,F) → Family (Operator d)}
    {s : 𝓓_{K}(E,F) → Series d}

open Polar.Parametric UnitAddTorus
open Rare.Box (Point)
variable [CompleteSpace F]

theorem LinearEntries.angular (hQ : LinearEntries Q)
    (hs : ∀ b, RapidModes.Represents θ n (Q b) (s b)) (hi : i < n)
    (x : Space d) (t : Angle d) :
    ∃ L : Dual K F, ∀ b, L b = (realSeries (s b i () x) t : ℂ) := by
  choose L hL using hQ.coefficient hs hi x
  let R := Complex.ofRealCLM.comp Complex.reCLM
  let A (k : lattice d) := mFourier (label k) t • L k
  refine pointwise (l := atTop (α := Finset (lattice d)))
    (T := fun u => R.comp (∑ k ∈ u, A k)) ?_
  intro b
  have ht := fast_of_rapid ((hs b).nice i)
  have hc : Summable (fun k : lattice d => mFourier (label k) t * s b i () x k) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul,Angular.unit_norm,one_mul] using (ht.summable x).norm
  have h := (R.continuous.tendsto _).comp hc.hasSum
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,sum_apply,A,smul_apply,hL,
    smul_eq_mul] using! h

theorem LinearEntries.smooth [FiniteDimensional ℝ E] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hQ : LinearEntries Q) (hs : ∀ b, RapidModes.Represents θ n (Q b) (s b)) (hi : i < n)
    {a : V → 𝓓_{K}(E,F)} (ha : Smooth a) {f : V → Space d} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : V × Point d =>
      realSeries (s (a w.1) i () (f w.1)) (project w.2)) := by
  choose T hT using fun w : V × Point d => hQ.angular hs hi (f w.1) (project w.2)
  have hw : Weak T := by
    intro b
    simp_rw [hT]
    have hu : ContDiff ℝ ∞ (fun w : V × Point d => (f w.1,w.2)) :=
      (hf.comp contDiff_fst).prodMk contDiff_snd
    have he := (smooth_series (fast_of_rapid ((hs b).nice i))).comp hu
    exact Complex.ofRealCLM.contDiff.comp he
  have hw' : Smooth (fun w : V × Point d => a w.1) := ha.comp contDiff_fst
  have hg := hw.smooth_eval hw'
  simp_rw [hT] at hg
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    (Complex.reCLM.contDiff.comp hg)

end BerryTabor.TestSpace
