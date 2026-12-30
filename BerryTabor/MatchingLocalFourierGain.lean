module

public import BerryTabor.MatchingLocalFourierOrder
public import BerryTabor.MatchingLocalFourierFatou
public import BerryTabor.MatchingLocalFourierSandwich

@[expose] public section


/-!
# Interior regularity from weak chart equations

A test supported on a smaller patch gains one order of momentum over
the larger input. At the final step the same comparison identifies the
local principal matrix with an explicit error on the graph norm scale.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instGainCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instGainProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Order

variable {A : Principal d} {a : ℝ → Label d → Point d → ℂ} {m : ℕ}

theorem scale_bounded (j m : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : ℝ) (u : Vec d) :
    ∃ w, Diagonal (scale j m t) h u w ∧ ‖w‖ ≤ ‖u‖ := by
  simpa only [one_mul] using diagonal_bounded (p := scale j m t)
    (fun x => (scale_pos j m ht x).le) zero_le_one
    (fun x => (scale_le j m ht x).trans (decay_le j x)) h u

theorem gain (ho : Order A a m) (j : ℕ) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u v w : Vec d},
      Tested f (a h) h u v → Diagonal (level A.weight (j+1)) h u w →
      ∃ z, Diagonal (level A.weight j) h (f.op volume u) z ∧
        ‖z‖ ≤ D * (‖u‖ + ‖v‖ + ‖w‖) := by
  obtain ⟨N,B,hb,hB,he⟩ := ho.scale_error j
  obtain ⟨M,hM,ht⟩ := ho.growth
  obtain ⟨C,hC,hc⟩ := switch_test f hf N hb hB
  obtain ⟨D,hD,hd⟩ := A.graph_estimate
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,he,self_mem_nhdsWithin,eventually_small zero_lt_one C]
    with h hg herr (hh : 0 < h) hsmall
  intro u v w hv hw
  apply diagonal_closed (by positivity) m
  intro t hp hp'
  obtain ⟨u',hu',hu⟩ := scale_bounded j m hp.le h (f.op volume u)
  obtain ⟨v',hv',hn⟩ := scale_bounded j m hp.le h v
  obtain ⟨z,hz⟩ := smooth_level A.pos hM ht hp hp' j hu'
  obtain ⟨y,hy,hy'⟩ := hc hh (fun x => mul_pos (A.pos x) (decay_pos _ _))
    (herr t hp.le hp') hv hw hu' hv'
  refine ⟨z,fun k => by rw [hz,hu',Complex.ofReal_mul,mul_assoc],(hg hz hy).trans ?_⟩
  have he' := hy'.trans (mul_le_of_le_one_left (norm_nonneg w) hsmall)
  have hu'' := hu.trans (cutoff_contract f u)
  exact mul_le_mul_of_nonneg_left (by linarith only [hu'',hn,he',norm_le_norm_sub_add y v']) hD

theorem finish (ho : Order A a m) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u v w : Vec d},
      Tested f (a h) h u v → Diagonal (level A.weight 1) h u w →
      ∃ z y, Diagonal A.weight h (f.op volume u) z ∧ A.Matrix h (f.op volume u) y ∧
        ‖y - v‖ ≤ h*C * ‖w‖ := by
  obtain ⟨N,B,hb,hB,he⟩ := ho.scale_error 0
  obtain ⟨C,hC,hc⟩ := switch_test f hf N hb hB
  obtain ⟨_,_,hd⟩ := ho.gain 0 f hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hd,he,self_mem_nhdsWithin] with h hg herr (hh : 0 < h)
  intro u v w hv hw
  obtain ⟨z,hz,_⟩ := hg hv hw
  have hid (v : Vec d) : Diagonal (scale 0 m 0) h v v := by
    intro k
    simp [scale,damp,decay]
  obtain ⟨y,hy,hy'⟩ := hc hh (fun x => mul_pos (A.pos x) (decay_pos _ _))
    (herr 0 le_rfl zero_le_one) hv hw (hid _) (hid _)
  exact ⟨z,y,by intro n; simpa only [level,decay,pow_zero,mul_one] using hz n,hy,hy'⟩

end Order
end BerryTabor.Toroidal.FourierLocal
