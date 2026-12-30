module

public import BerryTabor.RarePolarLift

@[expose] public section


/-!
# Iterating a single leading lift

The order-K physical defect is fixed throughout the induction.
A torus lift contributes O(h^K) immediately. The remainder is h
times another operator in the same class. No closure of the class
under left composition by AA* is needed.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular

variable {F Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K m : ℕ}

omit [CompleteSpace F] [CompleteSpace Y] in
theorem small.post_bounded {T : Map F Y} {B : Family (Operators Y)}
    (hb : Remainder 0 B) (ht : small K T) : small K (post B T) := by
  obtain ⟨C,hC,hc⟩ := hb
  obtain ⟨D,hD,hd⟩ := ht
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hc,hd] with h hc hd
  rw [pow_zero,mul_one] at hc
  rw [mul_assoc]
  exact ((B h).opNorm_comp_le (T h)).trans (mul_le_mul hc hd (norm_nonneg _) hC)

omit [CompleteSpace F] [CompleteSpace Y] in
theorem small.reduce {T : Map F Y} (ht : small K T) (hm : m ≤ K) : small m T := by
  obtain ⟨C,hC,hc⟩ := ht
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hc (hp : 0 < h) (hl : h < 1)
  exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hl.le hm) hC)

omit [CompleteSpace F] [CompleteSpace Y] in
theorem small.raise {T U R : Map F Y} {B : Family (Operators Y)}
    (ht : small (m+1) (post B U)) (hr : small m (post B R))
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, T h - U h = h • R h) :
    small (m+1) (post B T) := by
  obtain ⟨C,hC,hc⟩ := ht
  obtain ⟨D,hD,hd⟩ := hr
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,he,self_mem_nhdsWithin] with h hc hd he (hh : 0 < h)
  have he' : post B T h = post B U h + h • post B R h := by
    rw [post,post,post,sub_eq_iff_eq_add'.mp he,ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smul]
  rw [he',add_mul]
  refine (norm_add_le _ _).trans (add_le_add hc ?_)
  rw [norm_smul,Real.norm_of_nonneg hh.le,pow_succ',mul_left_comm D]
  exact mul_le_mul_of_nonneg_left hd hh.le

variable {d : ℕ} {S : Set (Space d)} {p : Series d} {θ : Offset d}
    {A T L : Map (Angular.Physical d) Y}

/-- Each member has a right factor matching only its principal symbol,
with that leading symbol compactly supported inside S. -/
def Liftable (K : ℕ) (θ : Offset d) (A : Map (Angular.Physical d) Y)
    (S : Set (Space d)) (ops : Set (Map (Angular.Physical d) Y)) : Prop :=
  ∀ T ∈ ops, ∃ U : Family (Operator d), ∃ q, RapidModes.Represents θ K U q ∧ Within q S ∧
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0,
      T h - after A (pullFamily (torusUnitary d) U) h = h • R h

theorem lift_iterate (ha : small 0 A)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p S)
    {ops : Set (Map (Angular.Physical d) Y)} (hb : ∀ T ∈ ops, small 0 T)
    (hl : Liftable K θ A S ops) (ht : T ∈ ops) (hm : m ≤ K) :
    small m (post (defect A ^ K) T) := by
  induction m generalizing T with
  | zero => exact small.post_bounded (bounded_power (bounded_defect ha) K) (hb _ ht)
  | succ m ih =>
    obtain ⟨U,q,hq,hs,R,hR,he⟩ := hl _ ht
    exact small.raise ((lifted_power ha hp hu hq hs).reduce hm) (ih hR (by omega)) he

theorem elliptic_of_lifts (ha : small 0 A) (hl : small 0 L)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p S)
    (b : RapidModes.TestCut S)
    {ops : Set (Map (Angular.Physical d) Y)} (hb : ∀ T ∈ ops, small 0 T)
    (hlift : Liftable K θ A S ops) (ht : after L (actionOperator θ b) ∈ ops) :
    Elliptic K (fourier A) (fourier L) (b.A θ) :=
  Elliptic.transfer (torusUnitary d)
    (elliptic_of_powers K ha hl (cut_power ha hp hu b)
      (lift_iterate ha hp hu hb hlift ht le_rfl))

end BerryTabor.Polar
