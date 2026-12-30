module

public import BerryTabor.RapidJointTerm

@[expose] public section


/-! # The Weyl product preserves rapid decay in smooth families -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff

variable {E J Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
    {L : Submodule ℤ E} {a b : Z → Y → Modes J E L}


theorem Joint.product (ha : Joint a) (hb : Joint b) (i : ℕ)
    (hs : ∀ j k l, Cube.Family (kernel a b i j k l)) :
    Joint (fun z y => productTerm (a z y) (b z y) i) where
  family j m := (ha.normal hb i j m (hs j)).tsum
  bound j n N p := by
    obtain ⟨C,hC,hC',hc⟩ := ha.dominated hb i n N j p
    let u : L × L → L × L := fun t => (t.2,t.1-t.2)
    have hu : Function.Injective u := by
      rintro ⟨m,k⟩ ⟨l,r⟩ h
      obtain ⟨hk,hm⟩ := Prod.mk.inj h
      dsimp only at hk hm
      subst r
      exact Prod.ext (sub_left_inj.mp hm) rfl
    have hh := (summable_prod_of_nonneg (f := C ∘ u) (fun _ => hC' _)).mp (hC.comp_injective hu)
    refine ⟨_,hh.2,fun m => tsum_nonneg fun k => hC' _,?_⟩
    filter_upwards [hc] with q hq
    intro m
    let F (k : L) := iteratedFDeriv ℝ n (kernel a b i j k (m-k) q.1) q.2
    have he : iteratedFDeriv ℝ n (component
        (fun z y => productTerm (a z y) (b z y) i) j m q.1) q.2 =
        ∑' k, F k := congrFun ((ha.normal hb i j m (hs j)).differentiate n q.1) q.2
    rw [he]

    have hg (k : L) : ‖F k‖ * (1+‖m‖)^N ≤ C (u (m,k)) := by
      have h := hq k (m-k)
      rw [add_sub_cancel] at h
      exact h
    have hf : Summable fun k => ‖F k‖ := by
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hh.1 m)
      exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right
        (norm_nonneg _)))).trans (hg k)
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hf) (by positivity)).trans ?_
    rw [← tsum_mul_right]
    exact (hf.mul_right _).tsum_le_tsum hg (hh.1 m)

end BerryTabor.Toroidal.RapidModes
