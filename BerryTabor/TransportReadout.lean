module

public import BerryTabor.TransportChannelTest
public import BerryTabor.TransportBound

@[expose] public section


/-! # Forward tests from the two physical readings alone -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Readout
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open Rare.Box (Label)

local instance instTransportReadoutSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instTransportReadoutProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Cross.Partition m J d X} {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}

theorem bound (U : Readout B θ A N) (hu : U.Covered U) : Bound B A := by
  classical
  choose C hC hc using fun j i => (U.pair U hu (j,i,i)).bound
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
      rw [Packet.scalar _ _ hp]
      simpa only [pair,Packet.localized,Integral.Localized.read,Integral.matrix,add_zero] using hh
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hx
    nlinarith [sq_nonneg (‖(U.packet j i).col h (Polar.actionPoint θ h z)‖ - 1)]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    ((hv j z).trans (mul_le_of_le_one_right hK (pow_le_one₀ hp.le hl.le))) ?_)
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i)).trans
    (Finset.single_le_sum (f := R) (fun k _ => hr k) (Finset.mem_univ j))

theorem tests (U : Readout B θ A N) (V : Readout B θ L N)
    (hu : U.Covered U) (hv : V.Covered V) (huv : U.Covered V) :
    Nonempty (IntegralTest N θ A A) ∧ Nonempty (IntegralTest N θ A L) ∧
      Nonempty (IntegralTest N θ L L) :=
  ⟨U.test U hu (U.bound hu) (U.bound hu), U.test V huv (U.bound hu) (V.bound hv),
    V.test V hv (V.bound hv) (V.bound hv)⟩

end BerryTabor.Canonical.Transport.Readout
