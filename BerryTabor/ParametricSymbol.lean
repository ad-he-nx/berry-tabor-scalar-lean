module

public import BerryTabor.ParametricAngular

@[expose] public section


/-!
# An open lower-order prescription from local families of Weyl coefficients

The functions supplied here are complex coefficients of a cut model,
prior to any reality argument for the energy compression. Local rapid
estimates on the finite-dimensional jet space suffice.
-/
noncomputable section
namespace BerryTabor.Polar.Parametric
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Rare.Box (Point Label)
open scoped ContDiff
variable {d n k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {O : Set (Space d)}

def LocallyFast (D : Set V) (b : V → lattice d → ℂ) : Prop :=
  ∀ v ∈ D, ∃ f : lattice d → V → ℂ, PhaseShift.Fast f ∧
    ∀ᶠ u in 𝓝 v, ∀ j, b u j = f j u

theorem LocallyFast.smooth {D : Set V} {b : V → lattice d → ℂ} (hb : LocallyFast D b) :
    ContDiffOn ℝ ∞ (fun x : V × Point d => realSeries (b x.1) (project x.2))
      {x | x.1 ∈ D} := by
  intro x hx
  obtain ⟨f,hf,he⟩ := hb x.1 hx
  apply ContDiffAt.contDiffWithinAt
  refine (smooth_series hf).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst (Y := Point d)).continuousAt.eventually he] with y hy
  rw [funext hy]

structure Response (O : Set (Space d)) (k : ℕ) where
  opened : IsOpen O
  coeff : ℕ → Input d k → lattice d → ℂ
  fast : ∀ i, 0 < i → i < order d → LocallyFast (Prod.fst ⁻¹' O) (coeff i)

namespace Response
variable (R : Response O k)

def rule : OpenPrescription O k where
  opened := R.opened
  lowerOrder i := if 0 < i ∧ i < order d then fun v => realSeries (R.coeff i v) else 0
  smooth i := by
    split
    · rename_i h
      exact (R.fast i h.1 h.2).smooth
    exact contDiffOn_const

theorem recovers {H : Space d → ℝ} (H₀ : Space d → ℝ) {i : ℕ}
    (hi : 0 < i) (hi' : i < order d) {x : Space d}
    {a : Modes Unit (Space d) (lattice d)} (ha : RapidModes a)
    (hu : RapidModes.Uniform a) (hh : Toroidal.adj a = a)
    (he : R.coeff i (jet k (fun _ => H) () x) = a () x) :
    modes (rawAmplitude R.rule H H₀ i) () x = a () x := by
  have hr := congrFun (congrFun (reconstruction ha hu hh) ()) x
  funext j
  have hs := congrFun hr j
  rw [modes_apply] at hs ⊢
  simp only [rawAmplitude,ite_eq_right hi.ne',rule,ite_eq_left (And.intro hi hi'),he]
  exact hs

end Response

theorem fast_of_rapid {a : Modes Unit (Space d) (lattice d)} (ha : RapidModes a) :
    PhaseShift.Fast (fun j => fun x => a () x j) := by
  refine ⟨fun j => (ha.good j).smooth (),fun n N => ?_⟩
  obtain ⟨B,hB,_,hb⟩ := ha.dominated n N
  exact ⟨B,hB,fun j => hb j ()⟩

def fixed (ho : IsOpen O) (a : Series d) (ha : ∀ i, RapidModes (a i)) : Response O 0 where
  opened := ho
  coeff i v := a i () v.1
  fast i _ _ _ _ := ⟨_,(fast_of_rapid (ha i)).comp
    (ContinuousLinearMap.fst ℝ (Space d) (Derivatives d 0)),.of_forall fun _ _ => rfl⟩

end BerryTabor.Polar.Parametric
