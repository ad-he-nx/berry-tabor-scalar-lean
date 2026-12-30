module

public import BerryTabor.Subcells
public import BerryTabor.MatchingFrequency
public import BerryTabor.MovingSupported
public import BerryTabor.MatchingChartLocal

@[expose] public section


/-! # A regular finite family with its own projected density -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Probe
open scoped ENNReal ContDiff
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (profile)

variable {n : ℕ} (V : PhaseBand) (O : ℕ → Set (Point (n+2))) (f : ℕ → Point (n+2) → ℝ)

structure Selection where
  m : ℕ
  L : ℚ
  κ : Fin m → ℕ
  F : Fin m → Batch.Frame (n+2)
  pos : 0 < L
  rat : ∀ i, (F i).rational
  sub : ∀ i, core (F i).lo L ⊆ interiorAction V O f (κ i)
  sep : Pairwise fun i k => κ i = κ k → Disjoint (core (F i).lo L) (core (F k).lo L)
  sign : ∀ i, ∀ x ∈ core (F i).lo L, if (F i).rev then partial₀ (f (κ i)) x < 0
    else 0 < partial₀ (f (κ i)) x
  patch : ∀ i, Jets.Patch (f (κ i)) (core (F i).lo L)

variable {V O f}
namespace Selection
variable (B : Selection V O f)

def cell (i : Fin B.m) := core (B.F i).lo B.L

def action (i : Fin B.m) := f (B.κ i) ∘ (B.F i).chart B.L

theorem length_pos : (0:ℝ) < B.L := Rat.cast_pos.mpr B.pos

def density :=
  (Batch.density fun i => profile (B.action i)).rescale ((B.L : ℝ)^(n+2))
    (pow_nonneg B.length_pos.le _)


theorem increasing (hf : ∀ j, ContDiff ℝ ∞ (f j)) (i : Fin B.m) :
    Cube.Increasing (B.action i) :=
  (B.F i).increasing B.length_pos (hf _) (B.sign i)

theorem contained (h : V.Projects O f) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∑ i, volume.real (B.cell i ∩ f (B.κ i) ⁻¹' s)) ≤ V.ν.real s := by
  let A (i : Fin B.m) := B.cell i ∩ f (B.κ i) ⁻¹' s
  have hm (i) : MeasurableSet (A i) :=
    measurableSet_Icc.inter ((hf _).continuous.measurable hs)
  have he : ∑ i, volume (A i) ≤ V.ν s := by
    rw [h.interior hf hne s hs]
    apply cells_le (κ := B.κ) hm (fun i => inter_subset_inter (B.sub i) Subset.rfl)
    exact fun i k hik hik' => (B.sep hik hik').mono inter_subset_left inter_subset_left
  have hn (i) (_ : i ∈ Finset.univ) : volume (A i) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (isCompact_Icc.measure_lt_top))
  simpa only [Measure.real, ENNReal.toReal_sum hn] using
    (ENNReal.toReal_mono (measure_ne_top _ _) he)

end Selection
end BerryTabor
