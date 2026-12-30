module

public import BerryTabor.RarePolarRepresent
public import BerryTabor.RareAmbient

@[expose] public section


/-!
# Counting active diagonals in a cross-chart product

Two compact action supports allow only O(h⁻ᵈ) possible frequency
differences, even for unrelated, unbounded shifts. Consequently an
entrywise bound of order 2d+1 suffices for an operator norm estimate
of order d+1 on disjoint physical tubes.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal
open Rare.Box (Point Label)

variable {d : ℕ}

def actionPoint (θ : Offset d) (h : ℝ) (z : Label d) : Space d :=
  h • ((integerAction d z : Space d) + θ h ())

def differences (S T : Set (Space d)) : Set (Point d) :=
  (fun t : Space d × Space d => coord d t.1 - coord d t.2) '' (S ×ˢ T)

theorem action_difference (θ η : Offset d) (h : ℝ) (z w : Label d) :
    coord d (actionPoint θ h (z+w)) - coord d (actionPoint η h z) =
      Rare.Box.site (coord d (θ h ()) - coord d (η h ())) h w := by
  simp only [actionPoint,map_smul,map_add,integerAction_coord]
  funext i
  simp only [Rare.Box.site,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Int.cast_add]
  ring

theorem difference_count {S T : Set (Space d)} (hs : IsCompact S) (ht : IsCompact T)
    (θ η : Offset d) :
    ∃ (C : ℝ) (Λ : ℝ → Finset (Label d)), 0 ≤ C ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * ((Λ h).card : ℝ) ≤ C ∧
        ∀ z w : Label d, actionPoint θ h (z+w) ∈ S → actionPoint η h z ∈ T → w ∈ Λ h := by
  let u := fun h => coord d (θ h ()) - coord d (η h ())
  have hd : IsCompact (differences S T) :=
    (hs.prod ht).image (((coord d).continuous.comp continuous_fst).sub
      ((coord d).continuous.comp continuous_snd))
  obtain ⟨B,_,hf,hh⟩ := Batch.Ambient.bound hd.isBounded u
  refine ⟨volume.real B,fun h => Batch.ambient (differences S T) h (u h),measureReal_nonneg,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  refine ⟨?_,?_⟩
  · rw [← Batch.Ambient.volume_eq _ hp]
    exact measureReal_mono hh hf
  intro z w hz hw
  rw [Batch.mem_ambient hd.isBounded hp]
  exact ⟨(actionPoint θ h (z+w),actionPoint η h z),⟨hz,hw⟩,action_difference θ η h z w⟩

theorem schur_finite {T : Operator d} (Λ : Finset (Label d)) {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ z w : Label d,
      ‖inner ℂ (e () (integerAction d (z+w))) (T (e () (integerAction d z)))‖ ≤
        if w ∈ Λ then C else 0) : ‖T‖ ≤ (Λ.card : ℝ) * C := by
  classical
  let f (w : Label d) := if w ∈ Λ then C else 0
  have hs : Summable f := summable_of_ne_finset_zero (s := Λ) fun w hw => ite_eq_right hw
  have he : (∑' w : Label d, f w) = (Λ.card : ℝ)*C := by
    rw [tsum_eq_sum (s := Λ) (fun w hw => ite_eq_right hw)]
    exact (Finset.sum_congr rfl (g := fun _ => C) fun w hw => ite_eq_left hw).trans (by simp)
  have hc' : ∀ w, 0 ≤ f w := fun w => by unfold f; split <;> first | exact hc | exact le_rfl
  rw [← he,← (integerAction d).symm.tsum_eq]
  refine schur (B := f ∘ (integerAction d).symm)
    ((integerAction d).symm.summable_iff.mpr hs) (fun l => hc' _) ?_
  intro k l
  obtain ⟨z,rfl⟩ := (integerAction d).surjective k
  obtain ⟨w,rfl⟩ := (integerAction d).surjective l
  simpa only [integerAction_add,Function.comp_apply,Equiv.symm_apply_apply,f] using hh z w

end BerryTabor.Polar
