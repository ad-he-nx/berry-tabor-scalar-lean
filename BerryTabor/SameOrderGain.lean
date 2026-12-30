module

public import BerryTabor.SameOrderClose

@[expose] public section


/-! # Interior gain with full-order semiclassical corrections -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

attribute [local instance] instGainCircle instGainProb
namespace SameOrder

variable {A : Principal d} {a : ℝ → Label d → Point d → ℂ} {m : ℕ}


theorem gain (ho : SameOrder A a m) (j : ℕ) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u v w : Vec d},
      Tested f (a h) h u v → Diagonal (level A.weight (j+1)) h u w →
      ∃ z, Diagonal (level A.weight j) h (f.op volume u) z ∧
        ‖z‖ ≤ D * (‖u‖ + ‖v‖ + ‖w‖) := by
  obtain ⟨N,B,hb,hB,he⟩ := ho.scale_error j
  obtain ⟨M,hM,ht⟩ := ho.growth
  obtain ⟨C,hC,hc⟩ := switch_matrix f hf N hb hB
  obtain ⟨D,hD,hd⟩ := ho.graph
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,he,self_mem_nhdsWithin,eventually_small zero_lt_one C]
    with h hg herr (hh : 0 < h) hsmall
  intro u v w hv hw
  apply diagonal_closed (by positivity) m
  intro t hp hp'
  obtain ⟨u',hu',hu⟩ := Order.scale_bounded j m hp.le h (f.op volume u)
  obtain ⟨v',hv',hn⟩ := Order.scale_bounded j m hp.le h v
  obtain ⟨z,hz⟩ := smooth_level A.pos hM ht hp hp' j hu'
  obtain ⟨y,hy,hy'⟩ := hc hh (fun x => mul_pos (A.pos x) (decay_pos _ _))
    (herr t hp.le hp') hv hw hu' hv'
  refine ⟨z,fun k => by rw [hz,hu',Complex.ofReal_mul,mul_assoc],(hg hz hy).trans ?_⟩
  have he' := hy'.trans (mul_le_of_le_one_left (norm_nonneg w) hsmall)
  have hu'' := hu.trans (cutoff_contract f u)
  exact mul_le_mul_of_nonneg_left (by linarith only [hu'',hn,he',norm_le_norm_sub_add y v']) hD

theorem finish (ho : SameOrder A a m) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u v w : Vec d},
      Tested f (a h) h u v → Diagonal (level A.weight 1) h u w →
      ∃ z y, Diagonal A.weight h (f.op volume u) z ∧ A.Matrix h (f.op volume u) y ∧
        ‖y - v‖ ≤ h*C * (‖w‖ + ‖z‖) := by
  obtain ⟨N,B,hb,hB,he⟩ := ho.scale_error 0
  obtain ⟨C,hC,hc⟩ := switch_matrix f hf N hb hB
  obtain ⟨_,_,hd⟩ := ho.gain 0 f hf
  obtain ⟨B,hB,hb⟩ := ho.close
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hd,he,hb,self_mem_nhdsWithin] with h hg herr hclose (hh : 0 < h)
  intro u v w hv hw
  obtain ⟨z,hz,_⟩ := hg hv hw
  have hid (v : Vec d) : Diagonal (scale 0 m 0) h v v := by
    intro k
    simp [scale,damp,decay]
  obtain ⟨y,hy,hy'⟩ := hc hh (fun x => mul_pos (A.pos x) (decay_pos _ _))
    (herr 0 le_rfl zero_le_one) hv hw (hid _) (hid _)
  have hz' : Diagonal A.weight h (f.op volume u) z := by
    intro n; simpa only [level,decay,pow_zero,mul_one] using hz n
  obtain ⟨q,hq,hq'⟩ := hclose hz' hy
  refine ⟨z,q,hz',hq,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub q y v).trans
  linarith only [hq',hy',mul_nonneg (mul_nonneg hh.le hC) (norm_nonneg z),
    mul_nonneg (mul_nonneg hh.le hB) (norm_nonneg w)]

end SameOrder
end BerryTabor.Toroidal.FourierLocal
