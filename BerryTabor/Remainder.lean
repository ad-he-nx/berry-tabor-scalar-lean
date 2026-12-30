module

public import BerryTabor.Filtered

@[expose] public section


/-! # The norm remainder ideal of bounded operator families -/
noncomputable section
namespace BerryTabor.Symbol.Remainder
open Filter Topology

variable {A : Type*} [NormedRing A] {K m n : ℕ} {X Y : Family A}

theorem zero : Remainder K (0 : Family A) :=
  ⟨0,le_rfl,Eventually.of_forall fun h => by simp⟩

theorem add (hx : Remainder K X) (hy : Remainder K Y) : Remainder K (X+Y) := by
  obtain ⟨C,hC,hx⟩ := hx
  obtain ⟨D,hD,hy⟩ := hy
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hx,hy] with h hh hk
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hh hk)

theorem neg (hx : Remainder K X) : Remainder K (-X) := by
  simpa only [Remainder,Pi.neg_apply,norm_neg] using hx

theorem sub (hx : Remainder K X) (hy : Remainder K Y) : Remainder K (X-Y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem smul [NormedAlgebra ℝ A] (hx : Remainder K X) (t : ℝ) :
    Remainder K (t • X) := by
  obtain ⟨C,hC,hx⟩ := hx
  refine ⟨‖t‖*C,by positivity,?_⟩
  filter_upwards [hx] with h hh
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem star [StarRing A] [CStarRing A] (hx : Remainder K X) :
    Remainder K (star X) := by
  simpa only [Remainder,Pi.star_apply,norm_star] using hx

theorem weaken (hx : Remainder m X) (hle : n ≤ m) : Remainder n X := by
  obtain ⟨C,hC,hx⟩ := hx
  refine ⟨C,hC,?_⟩
  filter_upwards [hx,self_mem_nhdsWithin,nhdsWithin_le_nhds
    (gt_mem_nhds zero_lt_one)] with h hh h₁ h₂
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (le_of_lt h₁) (le_of_lt h₂) hle) hC)

theorem mul (hx : Remainder m X) (hy : Remainder n Y) : Remainder (m+n) (X*Y) := by
  obtain ⟨C,hC,hx⟩ := hx
  obtain ⟨D,hD,hy⟩ := hy
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hx,hy] with h hh hk
  rw [Pi.mul_apply,pow_add,mul_mul_mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul hh hk (norm_nonneg _) ((norm_nonneg _).trans hh))

theorem sum {ι : Type*} (s : Finset ι) {x : ι → Family A}
    (h : ∀ i ∈ s, Remainder K (x i)) : Remainder K (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end BerryTabor.Symbol.Remainder
