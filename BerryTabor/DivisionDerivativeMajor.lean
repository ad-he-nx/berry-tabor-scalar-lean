module

public import BerryTabor.DivisionDerivativeTranslation
public import BerryTabor.DivisionDerivativeShift

@[expose] public section


/-! # The shifted symbol and its first momentum variation -/
noncomputable section
namespace BerryTabor.Canonical.Division.Sample
open Stationary MeasureTheory Set Topology Filter Function
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box renaming Point → VecP
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n k : ℕ} {r h : ℝ} {a : ℝ → E d × E d → ℂ}
open Transport.Plane
open Unity (Bounds ChartWindow CotangentAtlas coordinates)
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {W : ChartWindow P}

def Major (n k : ℕ) (u : VecP d × E d → ℂ) (C : ℝ) :=
  ∀ y t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun z => u (z,t)) y‖ ≤ C * (1 + ‖t‖)^k

theorem major_shifted (e : Bounds W a r) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ ξ, Major n k (shifted a h ξ) (C * symbolWeight r ξ) := by
  obtain ⟨k,D,hD,hs⟩ := translated d r
  obtain ⟨C,hC,hc⟩ := e.derivative n
  refine ⟨k,C * D,mul_nonneg hC hD,?_⟩
  filter_upwards [hc,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)] with h hh hl
  have ht : ‖h‖ ≤ 1 := (show ‖h‖ < 1 by simpa [Metric.mem_ball] using hl).le
  intro ξ y t i hi
  refine (hh i hi (ξ + h • coord d t) y).trans ?_
  have hu := shifted_near (ξ := ξ) (η := ξ) (t := t) (by simp) ht
  exact (mul_le_mul_of_nonneg_left (hs t ξ _ hu) hC).trans_eq (by ring)


theorem coordinates_smooth (ha : HasTemperateGrowth (a h)) (ξ : VecP d) :
    ContDiff ℝ ∞ (coordinates a h ξ) :=
  (coordinates_growth ha .id (HasTemperateGrowth.const ξ)).1

theorem major_variation (e : Bounds W a r) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ ξ η, ‖η-ξ‖ ≤ 1 → Major n k (shifted a h η - shifted a h ξ)
      (C * symbolWeight (r-1) ξ * ‖η-ξ‖) := by
  obtain ⟨k,D,hD,hs⟩ := translated d (r-1)
  obtain ⟨C,hC,hc⟩ := e.mixed n
  refine ⟨k,C * D,mul_nonneg hC hD,?_⟩
  filter_upwards [hc,e.smooth,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)]
    with h hh ha hl
  have ht : ‖h‖ ≤ 1 := (show ‖h‖ < 1 by simpa [Metric.mem_ball] using hl).le
  intro ξ η hη y t i hi
  change ‖iteratedFDeriv ℝ i
    (coordinates a h (η + h • coord d t) - coordinates a h (ξ + h • coord d t)) y‖ ≤ _
  rw [iteratedFDeriv_sub ((coordinates_smooth ha _).of_le (by simp))
    ((coordinates_smooth ha _).of_le (by simp)),Pi.sub_apply]
  have hx := shifted_near (ξ := ξ) (η := ξ) (t := t) (by simp) ht
  have he := pointwise hC (hh i hi y).1 (hh i hi y).2 hs hx (shifted_near hη ht)
  rw [add_sub_add_right_eq_sub] at he
  exact he.trans_eq (by ring)

end BerryTabor.Canonical.Division.Sample
