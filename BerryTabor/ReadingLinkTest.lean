module

public import BerryTabor.TransportChannelTest
public import BerryTabor.TransportBound

@[expose] public section


/-! # Forward tests after independent nonlinear changes in packet pairs -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Readout
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open Rare.Box (Label)

local instance instRechartedSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instRechartedProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Cross.Partition m J d X} {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}


variable (U : Readout B θ A N) (V : Readout B θ L N)

/-- The change of variable is chosen separately for each pair of measured columns.
    A canonical overlap yields these identities by `Integral.localized_packet`. -/
def Recharted : Prop := ∀ j i k, ∃ K : Integral.Localized θ, ∀ h : ℝ, 0 < h → ∀ I I' : E d,
    inner ℂ ((U.packet j i).col h I) ((V.packet j k).col h I') =
      Integral.value K.φ K.a h I I'

def asIntegral (hc : U.Recharted V) (x : J × Fin U.size × Fin V.size) : Integral.Localized θ :=
  (hc x.1 x.2.1 x.2.2).choose

theorem rechart_split (hc : U.Recharted V) (h : ℝ) (hh : 0 < h) (z w : Label d) :
    ∑ x, (U.asIntegral V hc x).read h z w =
      ∑ j, inner ℂ (∑ i, (U.packet j i).col h (Polar.actionPoint θ h (z+w)))
        (∑ k, (V.packet j k).col h (Polar.actionPoint θ h z)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun k _ => ((hc j i k).choose_spec h hh _ _).symm

theorem rechart_test (hc : U.Recharted V) (ha : Bound B A) (hl : Bound B L) :
    Nonempty (IntegralTest N θ A L) := by
  classical
  let e := Fintype.equivFin (J × Fin U.size × Fin V.size)
  let r := N+Polar.loss d
  obtain ⟨s,hs,hh⟩ := U.error
  obtain ⟨t,ht,ht'⟩ := V.error
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb,hb'⟩ := hl
  let W := s*b + (a+s)*t
  have hw : 0 ≤ W := by unfold W; positivity
  refine ⟨⟨⟨_,U.asIntegral V hc ∘ e.symm,∑ _ : J, W, Finset.sum_nonneg fun _ _ => hw,?_⟩⟩⟩
  filter_upwards [hh,ht',ha',hb',self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hu hv hA hL (hp : 0 < h) (h1 : h < 1) z w
  rw [← e.sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [U.rechart_split V hc h hp,tested,← B.inner_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  let x := (B.chart j).channel (A h (mFourierLp 2 (z+w)))
  let y := (B.chart j).channel (L h (mFourierLp 2 z))
  let u := ∑ i, (U.packet j i).col h (Polar.actionPoint θ h (z+w))
  let v := ∑ i, (V.packet j i).col h (Polar.actionPoint θ h z)
  have he : ‖u‖ ≤ a+s := by
    refine (norm_le_norm_sub_add u x).trans ?_
    rw [norm_sub_rev,add_comm]
    exact add_le_add (hA j _) ((hu j _).trans (mul_le_of_le_one_right hs (pow_le_one₀ hp.le h1.le)))
  have eq : inner ℂ x y - inner ℂ u v = inner ℂ (x-u) y + inner ℂ u (y-v) := by
    rw [inner_sub_left,inner_sub_right]; ring
  change ‖inner ℂ x y - inner ℂ u v‖ ≤ W*h^r
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul (hu j _) (hL j _) (norm_nonneg _) (by positivity)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul he (hv j _) (norm_nonneg _) (by positivity)))).trans_eq ?_)
  unfold W r
  ring

theorem rechart_bound (U : Readout B θ A N) (hu : U.Recharted U) : Bound B A := by
  classical
  choose C hC hc using fun j i => (U.asIntegral U hu (j,i,i)).bound
  obtain ⟨K,hK,hk⟩ := U.error
  let R (j : J) := ∑ i, (C j i + 1)
  have hr (j) : 0 ≤ R j := Finset.sum_nonneg fun i _ => add_nonneg (hC j i) zero_le_one
  refine ⟨K+∑ j, R j,add_nonneg hK (Finset.sum_nonneg fun j _ => hr j),?_⟩
  have hh := eventually_all.mpr fun j => eventually_all.mpr (hc j)
  filter_upwards [hh,hk,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he hv (hp : 0 < h) (hl : h < 1) j z
  have hb (i : Fin U.size) :
      ‖(U.packet j i).col h (Polar.actionPoint θ h z)‖ ≤ C j i + 1 := by
    have hh := he j i z 0
    have hx : ‖inner ℂ ((U.packet j i).col h (Polar.actionPoint θ h z))
        ((U.packet j i).col h (Polar.actionPoint θ h z))‖ ≤ C j i := by
      rw [(hu j i i).choose_spec h hp]
      simpa only [asIntegral,Integral.Localized.read,Integral.matrix,add_zero] using hh
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hx
    nlinarith [sq_nonneg (‖(U.packet j i).col h (Polar.actionPoint θ h z)‖ - 1)]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    ((hv j z).trans (mul_le_of_le_one_right hK (pow_le_one₀ hp.le hl.le))) ?_)
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i)).trans
    (Finset.single_le_sum (f := R) (fun k _ => hr k) (Finset.mem_univ j))

theorem rechart_tests (U : Readout B θ A N) (V : Readout B θ L N)
    (hu : U.Recharted U) (hv : V.Recharted V) (huv : U.Recharted V) :
    Nonempty (IntegralTest N θ A A) ∧ Nonempty (IntegralTest N θ A L) ∧
      Nonempty (IntegralTest N θ L L) :=
  ⟨U.rechart_test U hu (U.rechart_bound hu) (U.rechart_bound hu), U.rechart_test V huv (U.rechart_bound hu) (V.rechart_bound hv),
    V.rechart_test V hv (V.rechart_bound hv) (V.rechart_bound hv)⟩

end BerryTabor.Canonical.Transport.Readout
