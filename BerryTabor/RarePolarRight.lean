module

public import BerryTabor.RarePolarResidual
public import BerryTabor.RarePolarFactor
public import BerryTabor.RareCriticalBound

@[expose] public section


/-!
# A graph module under scalar right factors

Only membership of A·Op(b) in the graph space is required for
compactly supported angle symbols b. No formula for its principal
symbol and no closure under composition on the physical side are
required. After lifting the leading term, iteration first recovers
uniform boundedness from the polynomial estimate, and then yields
the all-orders range estimate.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance polarRightMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance polarRightProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K M : ℕ} {D : Set (Space d)} {p : Series d} {θ : Offset d}
    {A T L : Map (Angular.Physical d) Y}

structure RightSpace (θ : Offset d) (A : Map (Angular.Physical d) Y)
    (D : Set (Space d)) where
  ops : Submodule ℂ (Map (Angular.Physical d) Y)
  loss : ℕ
  right : ∀ b : Factor D, b.lift θ A ∈ ops
  localTest : ∀ T ∈ ops, ∃ b : Factor D,
    Critical.Regular.Weighted loss ops T (fun z : D × Angle d => b.f z.1 z.2) ∧
    Nonempty (Test θ A T D (fun z => b.f z.1 z.2))

namespace RightSpace

variable (R : RightSpace θ A D)

omit [CompleteSpace Y] in
theorem zero_signal (ht : T ∈ R.ops)
    (hz : ∀ (x : D) (w : Label d), Tendsto (signal θ A T x w) (𝓝[>] 0) (𝓝 0)) :
    ∃ V ∈ R.ops, ∀ᶠ h : ℝ in 𝓝[>] 0, T h = h • V h := by
  obtain ⟨b,hb,⟨F⟩⟩ := R.localTest _ ht
  apply hb.covered.divide
  funext ⟨x,t⟩
  have he : b.f x = 0 := by
    refine fourier_unique (b.regular.angular _) continuous_const ?_
    intro w
    have hh := tendsto_nhds_unique (F.limit x w) (hz x w)
    exact hh.trans (by simp [mFourierCoeff])
  exact congrFun he t

theorem single (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (ht : T ∈ R.ops) :
    ∃ b : Factor D, ∃ V ∈ R.ops, ∀ᶠ h : ℝ in 𝓝[>] 0,
      T h - b.lift θ A h = h • V h := by
  obtain ⟨b,_,⟨F⟩⟩ := R.localTest _ ht
  refine ⟨b,R.zero_signal (R.ops.sub_mem ht (R.right b)) ?_⟩
  intro x w
  have hh := (F.limit x w).sub (b.limit hk hp hu ho x.property w)
  rw [sub_self] at hh
  refine hh.congr' (Eventually.of_forall fun h => ?_)
  rw [signal_apply,signal_apply,signal_apply,sub_apply,inner_sub_right]

theorem liftable (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) : Liftable K θ A D R.ops := by
  intro T ht
  obtain ⟨b,V,hV,he⟩ := R.single hk hp hu ho ht
  exact ⟨_,_,b.represented θ K,b.within K,V,hV,he⟩

omit [CompleteSpace Y] in
theorem lift_bound (ha : small 0 A) (θ : Offset d) (b : Factor D) :
    small 0 (b.lift θ A) := by
  apply small.after_bounded ha
  obtain ⟨C,hC,hc⟩ := RapidModes.quant_bound θ b.rapid
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with h hc
  change ‖(identify _).comp ((b.op θ h).comp (identify _))‖ ≤ _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (identify_bound _)).trans
    ((comp_identify_le (torusUnitary d).symm _).trans hc)

theorem improve (ha : small 0 A) (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (hM : ∀ T ∈ R.ops, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, h^M * ‖T h‖ ≤ C) (ht : T ∈ R.ops) :
    small 0 T := by
  induction M generalizing T with
  | zero => simpa only [small,pow_zero,one_mul,mul_one] using hM _ ht
  | succ m ih =>
    refine ih ?_ ht
    intro U hU
    obtain ⟨b,V,hV,he⟩ := R.single hk hp hu ho hU
    obtain ⟨C,hC,hc⟩ := hM _ hV
    obtain ⟨B,hB,hb⟩ := (lift_bound ha θ b).zero_bound
    refine ⟨B+C,by positivity,?_⟩
    filter_upwards [hc,hb,he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h hc hb he (hh : 0 < h) (hl : h < 1)
    rw [sub_eq_iff_eq_add'.mp he]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hh.le _)).trans ?_
    rw [mul_add,norm_smul,Real.norm_of_nonneg hh.le,← mul_assoc,← pow_succ]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hl.le)).trans hb) hc

theorem bounded (ha : small 0 A) (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (ht : T ∈ R.ops) : small 0 T :=
  R.improve (M := R.loss) ha hk hp hu ho (fun _ h => (R.localTest _ h).choose_spec.1.bound) ht

theorem elliptic (ha : small 0 A) (hl : small 0 L) (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (b : RapidModes.TestCut D) (ht : after L (actionOperator θ b) ∈ R.ops) :
    Elliptic K (fourier A) (fourier L) (b.A θ) :=
  elliptic_of_lifts ha hl hp hu b (fun _ => R.bounded ha hk hp hu ho) (R.liftable hk hp hu ho) ht

end RightSpace
end BerryTabor.Polar
