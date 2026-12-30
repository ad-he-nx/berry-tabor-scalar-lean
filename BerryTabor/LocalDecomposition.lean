module

public import BerryTabor.TransportIndependence

@[expose] public section


/-! # The finite jet can be read from any valid decomposition of the columns -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions Polar
open Rare.Box (Label)

variable {d n N : ℕ} {M : Type} [MeasurableSpace M] {m : Measure M}
    {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}


local instance decomMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance decomProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Decomposition

def series (N : ℕ) (f : Fin n → Term d) : Polar.Series d :=
  truncate N (result f).coefficients

variable {f : Fin n → Term d}

theorem mixed (h : Decomposition N θ (tested A L) f) (hA : Limited θ A) (hL : Limited θ L) :
    Polar.Mixed N θ A L (series N f) where
  nice i := by
    rw [series,truncate]
    split
    · exact (result f).rapid i
    exact RapidModes.zero
  uniform i := by
    rw [series,truncate]
    split
    · exact (result f).uniform i
    exact RapidModes.Uniform.zero
  trunc i hi := by simp [series,truncate,not_lt.mpr hi]
  error := by
    obtain ⟨B,hB,hb,he⟩ := h.jet.estimate (hA.band hL)
      (fun i _ => (result f).rapid i)
    refine ⟨B,hB,hb,?_⟩
    filter_upwards [he] with h hh z w
    have hu : mixedEntry N θ (series N f) h z w =
        complexEntry N θ (result f).coefficients h z w := by
      unfold mixedEntry complexEntry
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [series,truncate,ite_eq_left (Finset.mem_range.mp hi)]
    rw [hu]
    exact hh z w


theorem unique (h : Decomposition N θ (tested A L) f)
    (T : IntegralTest N θ A L) (ha : Limited θ A) (hl : Limited θ L) :
    T.symbol = series N f :=
  (T.mixed ha hl).rep.unique (h.mixed ha hl).rep

variable {V : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}

theorem change_right (h : Decomposition N θ (tested A V) f)
    (ha : Polar.small 0 A)
    (hv : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖L h (mFourierLp 2 z) - V h (mFourierLp 2 z)‖ ≤ K * h^(N+Polar.loss d)) :
    Decomposition N θ (tested A L) f := by
  obtain ⟨K,hK,hr⟩ := hv
  obtain ⟨U,hU,hu⟩ := ha.zero_bound
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨U*K+C,by positivity,?_⟩
  filter_upwards [hr,hu,hc] with t ht he hh z w
  have hb : ‖A t (mFourierLp 2 (z+w))‖ ≤ U := by
    have hu := (A t).le_of_opNorm_le he (mFourierLp 2 (z+w))
    rwa [show ‖mFourierLp 2 (z+w)‖ = 1 from orthonormal_mFourier.1 _,mul_one] at hu
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tested A V t z w) _).trans (add_le_add ?_ (hh z w))
  unfold tested
  rw [← inner_sub_right,mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hb (ht z) (norm_nonneg _) hU)

end Decomposition
end BerryTabor.Canonical.Transport
