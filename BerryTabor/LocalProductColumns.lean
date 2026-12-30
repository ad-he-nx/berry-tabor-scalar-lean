module

public import BerryTabor.LocalProduct

@[expose] public section


/-!
# Compactly cut local products on arbitrary smooth test functions

If P composed with a phase-space cutoff has a local left symbol to finite
order, both amplitudes can be obtained by exact composition. The estimate
on the remainder concerns the original, uncut L² space and does not
involve any oscillatory test, torus, lattice, or choice of phase.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions PhaseShift Polar
open scoped ContDiff
open Rare.Box (Label)

local instance productColumnMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance productColumnProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition m J d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace Atom
variable (T : Atom B P D tube) (r : ProductRule T.U P N)

theorem product_columns (θ : Offset d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖(T.changeColumn (T.input r)).second θ h (mFourierLp 2 z) -
       (T.changeColumn (T.resultColumn r)).first θ h (mFourierLp 2 z)‖ ≤ K * h^N := by
  obtain ⟨K,hK,hr⟩ := r.action
  obtain ⟨L,hL,hb⟩ := T.C.bounded θ
  refine ⟨K * L,mul_nonneg hK hL,?_⟩
  filter_upwards [hr,hb,self_mem_nhdsWithin] with h hh hL' (hp : 0 < h) z
  obtain ⟨R,hR,ht⟩ := hh
  let I := actionPoint θ h z
  obtain ⟨hu,hc⟩ := T.C.regular h I
  have hg := ht _ _ _ hu hc (state_mem T.G.smooth T.C.smooth T.C.compact T.t h I)
    (state_mem T.G.smooth (T.input r).smooth (T.input r).compact T.t h I)
    (state_mem T.G.smooth (T.resultColumn r).smooth (T.resultColumn r).compact T.t h I)
    ((T.input_image r).1 h hp I) ((T.output_image r).1 h hp I)
  have he := graph_apply hg (columnScale d T.t h)
  rw [← map_smul] at he
  have hv : ‖vector T.G.smooth T.C.smooth T.C.compact T.t h I‖ ≤ L := by
    have hu := (T.C.A θ h).le_of_opNorm_le hL' (mFourierLp 2 z)
    have hz : ‖mFourierLp 2 z‖ = 1 := orthonormal_mFourier.1 z
    rwa [hz,mul_one,Window.Column.A,operator_column _ _ _ _ _ hp] at hu
  rw [first,ContinuousLinearMap.comp_apply,Window.Column.A,operator_column _ _ _ _ _ hp]
  rw [← Polar.fourier_apply,second,synth_apply ((T.changeColumn (T.input r)).finite_output θ hp),output]
  exact (congrArg norm he).le.trans ((R.le_of_opNorm_le_of_le hR hv).trans_eq (by ring))

theorem product_sum (p : Fin n → Atom B P D tube) (s : ∀ i, ProductRule (p i).U P N) (θ : Offset d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖(∑ i, ((p i).changeColumn ((p i).input (s i))).second θ) h (mFourierLp 2 z) -
        (∑ i, ((p i).changeColumn ((p i).resultColumn (s i))).first θ) h (mFourierLp 2 z)‖ ≤ K * h^N := by
  choose K hK hr using fun i => (p i).product_columns (s i) θ
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,?_⟩
  filter_upwards [eventually_all.mpr hr] with h hh z
  simp only [Finset.sum_apply,sum_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh i z)

end Atom
end BerryTabor.Canonical.Transport
