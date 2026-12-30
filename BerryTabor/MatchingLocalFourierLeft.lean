module

public import BerryTabor.MatchingLocalFourierDual

@[expose] public section


/-!
# Classical left quantization on smooth vectors

For a plane wave times a smooth localization, the defining series is
absolutely convergent in L². Scalar symbols may be complex below their
real principal term.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instLeftCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instLeftProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open scoped _root_.Classical in
def left (a : Point d → Angle d → ℂ) (h : ℝ) (v : Vec d) : Vec d :=
  if ha : ∀ ξ, Continuous (a ξ) then ∑' k, planeOutput a ha h v k else 0

theorem left_entries {a : Point d → Angle d → ℂ} {p : Point d → ℝ} {D h : ℝ}
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a)
    (hh : 0 < h) (hh' : h ≤ 1) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) (n : Label d) :
    Classical.Entries a h (plane f n) (left a h (plane f n)) := by
  rw [left,dite_eq_left ha.continuous]
  exact planeOutput_entries (planeOutput_summable (ha := ha.continuous) hp hD
    ha.bound hh hh' f hf n).hasSum

namespace Classical

variable (A : Classical d) {u : ℝ → Point d → Angle d → ℂ}

theorem total_bound (hu : A.Lower u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      AngularBounds A.weight C (A.total (u h) h) := by
  obtain ⟨D,hD,ha⟩ := A.angular
  obtain ⟨E,hE,he⟩ := A.lower_bound hu
  refine ⟨D+E,add_nonneg hD hE,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hb (hh : 0 < h) (hh' : h < 1)
  have heq (ξ) : A.total (u h) h ξ ∘ project =
      asAngular A.val ξ ∘ project + (fun y => (h:ℂ) • (u h ξ ∘ project) y) := rfl
  refine ⟨fun ξ => ?_,fun ξ t => ?_,fun ξ y => ?_⟩
  · rw [heq]
    exact (ha.smooth ξ).add ((hb.smooth ξ).const_smul (h:ℂ))
  · unfold total
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_of_nonneg hh.le,add_mul]
    exact add_le_add (ha.bound _ _)
      ((mul_le_of_le_one_left (norm_nonneg _) hh'.le).trans (hb.bound _ _))
  rw [heq,iteratedFDeriv_add (i := decayOrder d) ((ha.smooth ξ).of_le (by simp))
    (((hb.smooth ξ).const_smul (h:ℂ)).of_le (by simp)),Pi.add_apply,
    show (fun y => (h:ℂ) • (u h ξ ∘ project) y) = (h:ℂ) • (u h ξ ∘ project) from rfl,
    iteratedFDeriv_const_smul_apply ((hb.smooth ξ).of_le (by simp)).contDiffAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_of_nonneg hh.le,add_mul]
  exact add_le_add (ha.derivative _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) hh'.le).trans (hb.derivative _ _))

end Classical
end BerryTabor.Toroidal.FourierLocal
