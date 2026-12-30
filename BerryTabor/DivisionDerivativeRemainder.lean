module

public import BerryTabor.DivisionDerivativeMajor

@[expose] public section


/-!
# The translated principal symbol differs by an order-h term

The loss caused by displacement h·t is one additional power of the
auxiliary Fourier variable, which the Schwartz weight absorbs.
-/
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

theorem shifted_principal (e : Bounds W a r) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    ∀ ξ y (t : E d), ∀ i ≤ n, ‖iteratedFDeriv ℝ i
      (coordinates a 0 (ξ+h • coord d t) - coordinates a 0 ξ) y‖ ≤
        h * (C * symbolWeight r ξ) * (1 + ‖t‖)^k := by
  obtain ⟨k,D,hD,hs⟩ := translated d (r-1)
  obtain ⟨C,hC,hc⟩ := e.mixed n
  have hh := hc.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  have ha := e.smooth.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  have hd := directCost_pos d
  refine ⟨k+1,C * D * (1 + directCost d),by positivity,?_⟩
  intro h hp hl ξ y t i hi
  rw [iteratedFDeriv_sub ((coordinates_smooth ha _).of_le (by simp))
    ((coordinates_smooth ha _).of_le (by simp)),Pi.sub_apply]
  have hx : ‖ξ-ξ‖ ≤ 1 + ‖coord d t‖ := by simp; positivity
  have hy := shifted_near (ξ := ξ) (η := ξ) (t := t) (h := h) (by simp)
    (by rwa [Real.norm_of_nonneg hp])

  have he := pointwise hC (hh i hi y).1 (hh i hi y).2 hs hx hy
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp] at he
  have ht : ‖coord d t‖ ≤ (1+directCost d) * (1+‖t‖) := by linarith [coord_shift t]
  have hz := (symbolWeight_pos (r-1) ξ).le
  have hv := (symbolWeight_pos r ξ).le
  refine he.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weight_mono r ξ) hD) (by positivity)) hC)
    (mul_le_mul_of_nonneg_left ht hp) (by positivity) (by positivity)).trans_eq ?_)
  rw [pow_succ]
  ring

theorem shifted_higher (e : Bounds W a r) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ ξ y (t : E d), ∀ i ≤ n, ‖iteratedFDeriv ℝ i
      (coordinates a h (ξ+h • coord d t) - coordinates a 0 (ξ+h • coord d t)) y‖ ≤
        h * (C * symbolWeight r ξ) * (1 + ‖t‖)^k := by
  obtain ⟨k,D,hD,hs⟩ := translated d r
  obtain ⟨C,hC,hc⟩ := e.remainder n
  refine ⟨k,C * D,mul_nonneg hC hD,?_⟩

  filter_upwards [hc,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hh (hp : 0 < h) (hl : h < 1)
  intro ξ y t i hi
  refine (hh i hi (ξ + h • coord d t) y).trans ?_
  have hu := shifted_near (ξ := ξ) (η := ξ) (t := t) (h := h) (by simp)
    (by rw [Real.norm_of_nonneg hp.le]; exact hl.le)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hs t ξ _ hu) hC) hp.le).trans_eq (by ring)


theorem major_remainder (e : Bounds W a r) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ ξ, Major n k (shifted a h ξ - shifted a 0 ξ) (h * (C * symbolWeight r ξ)) := by
  obtain ⟨k,C,hC,hc⟩ := shifted_higher e n
  obtain ⟨l,D,hD,hd⟩ := shifted_principal e n
  have ha := e.smooth.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  refine ⟨k+l,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    e.smooth.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
    with h hh (hp : 0 < h) (hl : h < 1) ht
  intro ξ y t i hi
  let z := ξ + h • coord d t
  change ‖iteratedFDeriv ℝ i
    (coordinates a h z - coordinates a 0 (ξ + (0:ℝ) • coord d t)) y‖ ≤ _
  rw [zero_smul,add_zero,← sub_add_sub_cancel _ (coordinates a 0 z)]
  have hu : ContDiff ℝ ∞ (coordinates a h z - coordinates a 0 z) :=
    (coordinates_smooth ht z).sub (coordinates_smooth ha z)
  have hv : ContDiff ℝ ∞ (coordinates a 0 z - coordinates a 0 ξ) :=
    (coordinates_smooth ha z).sub (coordinates_smooth ha ξ)
  rw [iteratedFDeriv_add (hu.of_le (by simp)) (hv.of_le (by simp)),Pi.add_apply]

  have hw := (symbolWeight_pos r ξ).le
  refine (norm_add_le _ _).trans ((add_le_add (hh ξ y t i hi)
    (hd h hp.le hl.le ξ y t i hi)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (powers (norm_nonneg t) (Nat.le_add_right k l)) (by positivity))
      (mul_le_mul_of_nonneg_left
        (powers (norm_nonneg t) (Nat.le_add_left l k)) (by positivity))).trans_eq ?_
  ring

end BerryTabor.Canonical.Division.Sample
