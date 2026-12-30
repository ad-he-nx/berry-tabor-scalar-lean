module

public import BerryTabor.TransportIntegrated
public import BerryTabor.TransportColumn

@[expose] public section


/-!
# Integral tests from a shared square partition

A single family of packet readings for each physical operator suffices.
Corrections are measured before pairing, in the norm of the channel.
No approximation is required for the inserted source atoms themselves.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open Rare.Box (Label)

local instance instTransportChannelTestSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instTransportChannelTestProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Cross.Partition m J d X} {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}

structure Readout (B : Cross.Partition m J d X) (θ : Offset d)
    (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)) (N : ℕ) where
  size : ℕ
  support : Set X
  packet : ∀ j, Fin size → Packet (B.physical j) ∅ support
  error : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j z,
    ‖(B.chart j).channel (A h (mFourierLp 2 z)) -
      ∑ i, (packet j i).col h (Polar.actionPoint θ h z)‖ ≤ C*h^(N+Polar.loss d)

namespace Readout
variable (U : Readout B θ A N) (V : Readout B θ L N)

def Covered := ∀ j i k, Integral.Covered θ
  (Integral.delta (U.packet j i).φ (V.packet j k).φ)
  (Integral.product (U.packet j i).a (V.packet j k).a (U.packet j i).t (V.packet j k).t)

def Bound (B : Cross.Partition m J d X)
    (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j z,
    ‖(B.chart j).channel (A h (mFourierLp 2 z))‖ ≤ K

def pair (hc : U.Covered V) (x : J × Fin U.size × Fin V.size) : Integral.Localized θ :=
  (U.packet x.1 x.2.1).localized (V.packet x.1 x.2.2) θ (hc _ _ _)

theorem split (hc : U.Covered V) (h : ℝ) (hh : 0 < h) (z w : Label d) :
    ∑ x, (U.pair V hc x).read h z w =
      ∑ j, inner ℂ (∑ i, (U.packet j i).col h (Polar.actionPoint θ h (z+w)))
        (∑ k, (V.packet j k).col h (Polar.actionPoint θ h z)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun k _ => ((U.packet j i).scalar (V.packet j k) hh _ _).symm

theorem test (hc : U.Covered V) (ha : Bound B A) (hl : Bound B L) :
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
  refine ⟨⟨⟨_,U.pair V hc ∘ e.symm,∑ _ : J, W, Finset.sum_nonneg fun _ _ => hw,?_⟩⟩⟩
  filter_upwards [hh,ht',ha',hb',self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hu hv hA hL (hp : 0 < h) (h1 : h < 1) z w
  rw [← e.sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [U.split V hc h hp,tested,← B.inner_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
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

variable {D : Set (E d)} {tube : Set (E d) → Set X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

set_option maxHeartbeats 800000 in
def atoms (B : Cross.Partition m J d X) (p : Fin n → Atom B P D tube) (θ : Offset d) (N : ℕ) :
    Readout B θ (∑ i, (p i).first θ) N where
  size := n
  support := tube ∅
  packet j i := ((p i).restrict ∅ (empty_subset _) isCompact_empty).measured j
  error := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) j z
    have hu (i : Fin n) : (B.chart j).channel ((p i).first θ h (mFourierLp 2 z)) =
        (((p i).restrict ∅ (empty_subset _) isCompact_empty).measured j).col h
          (Polar.actionPoint θ h z) :=
      Piece.measure ((p i).restrict ∅ (empty_subset _) isCompact_empty) j hh z
    simp only [Finset.sum_apply,sum_apply,map_sum,hu,sub_self,norm_zero,zero_mul,le_refl]

end Readout
end BerryTabor.Canonical.Transport
