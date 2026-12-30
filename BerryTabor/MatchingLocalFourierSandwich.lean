module

public import BerryTabor.MatchingLocalFourierMixed

@[expose] public section


/-! # Localizing a classical left symbol between two fixed test functions -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instSandwichCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instSandwichProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

theorem cutoff_contract (f : SquareCut (Angle d)) (u : Vec d) : ‖f.op volume u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [f.op_apply u] with t ht
  rw [ht]
  exact f.pointwise u t

theorem cutoff_nested {f g : SquareCut (Angle d)} (hg : ∀ t, f.val t ≠ 0 → g.val t = 1)
    (u : Vec d) : f.op volume (g.op volume u) = f.op volume u := by
  apply Lp.ext
  filter_upwards [f.op_apply _,g.op_apply u,f.op_apply u] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases h : f.val t = 0
  · simp [h]
  simp [hg t h]

theorem triangle (a b c d : Vec d) :
    ‖a-d‖ ≤ ‖a-b‖ + ‖b-c‖ + ‖c-d‖ := by
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  exact (dist_triangle a c d).trans (add_le_add (dist_triangle _ _ _) le_rfl)

namespace Classical

variable (A : Classical d)

theorem sandwich {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hm : A.MixedBounds)
    (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project)) :
    ∃ C : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {r : Point d → Angle d → ℂ}, AngularBounds A.weight D r →
      ∀ {g : ℝ} {u w v y : Vec d}, 0 ≤ g → Diagonal A.weight h u w →
      Entries (A.total r h) h u y → ‖w‖ ≤ E * g → ‖f.op volume y - v‖ ≤ h*E*g →
      A.principal.Equation h (f.op volume u) v C g := by
  obtain ⟨N,K,hK,hk⟩ := A.principal.weight_shift
  obtain ⟨_,_,ht⟩ := commute f hs N hK
  obtain ⟨L,hL,hc⟩ := A.principal.commutator (A.difference hm) f hs
  let B := ∑' k : Label d, envelope D k
  have hB : 0 ≤ B := tsum_nonneg (envelope_nonneg hD)
  let C := (L+B+1)*E
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,?_⟩
  intro h hh hh' r hr g u w v y hg hw hy he hb
  obtain ⟨w',hw',_⟩ := ht hh (fun n => A.temperate.pos _) (hk h hh hh') hw hw
  obtain ⟨w₀, y₀, hw₀,hy₀,he₀⟩ := A.equation hD le_rfl hh le_rfl hr hw hy
    (by simp : ‖y-y‖ ≤ h*0*0)
  have heq : w₀ = w := Matching.coeff_ext mFourierBasis fun n => (hw₀ n).trans (hw n).symm
  rw [heq,add_zero,add_zero] at he₀
  obtain ⟨z,hz,hz'⟩ := hc hh hh' hw hy₀
  refine ⟨w',z,hw',hz,?_⟩
  have hu : ‖f.op volume y₀ - f.op volume y‖ ≤ h*B*‖w‖ := by
    rw [← map_sub]
    exact (cutoff_contract f _).trans he₀
  refine (triangle z (f.op volume y₀) (f.op volume y) v).trans
    ((add_le_add (add_le_add hz' hu) hb).trans ?_)
  calc
    _ = h*(L+B)*‖w‖ + h*E*g := by ring
    _ ≤ h*(L+B)*(E*g) + h*E*g := by gcongr
    _ = h*C*g := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (mul_nonneg hh.le hC)

end Classical
end BerryTabor.Toroidal.FourierLocal
