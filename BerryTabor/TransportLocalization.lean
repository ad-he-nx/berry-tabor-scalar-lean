module

public import BerryTabor.CanonicalPhysical
public import BerryTabor.TransportPair
public import BerryTabor.ChannelError

@[expose] public section


/-!
# Disjoint phase tubes with a finite-order error on each active column

No exact global oscillatory representation, common shear, matching of lifts,
or prior operator norm estimate on a sum of approximating packets is needed.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n m : ℕ} {X : Type} {L R : Set (E d)} {S T : Set X}
    {physical : E d × E d → X} {θ η : Offset d}

theorem finite_decay (A : Fin n → Packet physical L S) (B : Fin m → Packet physical R T)
    (hL : IsCompact L) (hR : IsCompact R) (hd : Disjoint S T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ I ∈ L, ∀ J ∈ R,
      ‖inner ℂ (∑ i, (A i).col h I) (∑ j, (B j).col h J)‖ ≤ C*h^N := by
  choose C hC hc using fun i j => (A i).decay (B j) hL hR hd N
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hC i j,?_⟩
  intro h hh I hI J hJ
  exact ChannelError.finite_pair _ _ C _ fun i j => hc i j h hh I hI J hJ

variable {M J : Type} [MeasurableSpace M] {μ : Measure M} [Fintype J]
    {A B : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)}
    {P : Cross.Partition μ J d X}

/-- A finite-order column approximation after a square partition on the base.
    The number of terms and the phases may depend on the compact action set.
    No compatibility of two different expansions is required. -/
def Local (P : Cross.Partition μ J d X) (θ : Offset d)
    (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)) (L : Set (E d)) (S : Set X) (N : ℕ) : Prop :=
  ∀ j, ∃ (n : ℕ) (C : Fin n → Packet (P.physical j) L S) (c : ℝ), 0 ≤ c ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d, Polar.actionPoint θ h z ∈ L →
      ‖(P.chart j).channel (A h (mFourierLp 2 z)) -
        ∑ i, (C i).col h (Polar.actionPoint θ h z)‖ ≤ c*h^N

theorem channel_bound (P : Cross.Partition μ J d X) (j : J) (ha : Polar.small 0 A) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖(P.chart j).channel (A h (mFourierLp 2 z))‖ ≤ a := by
  obtain ⟨a,ha,hh⟩ := ha.zero_bound
  refine ⟨‖(P.chart j).channel‖ * a,by positivity,?_⟩
  filter_upwards [hh] with h hh z
  refine ((P.chart j).channel.le_opNorm _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : ‖mFourierLp 2 z‖ = 1 := orthonormal_mFourier.1 z
  exact ((A h).le_of_opNorm_le hh _).trans_eq (by rw [he,mul_one])

set_option maxHeartbeats 650000 in
theorem Local.decay {N : ℕ} (hA : Local P θ A L S N) (hB : Local P η B R T N)
    (ha : Polar.small 0 A) (hb : Polar.small 0 B)
    (hL : IsCompact L) (hR : IsCompact R) (hd : Disjoint S T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      Polar.actionPoint θ h z ∈ L → Polar.actionPoint η h w ∈ R →
      ‖inner ℂ (A h (mFourierLp 2 z)) (B h (mFourierLp 2 w))‖ ≤ C*h^N := by
  have aux (j : J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      Polar.actionPoint θ h z ∈ L → Polar.actionPoint η h w ∈ R →
      ‖inner ℂ ((P.chart j).channel (A h (mFourierLp 2 z)))
        ((P.chart j).channel (B h (mFourierLp 2 w)))‖ ≤ C*h^N := by
    obtain ⟨n,U,c,hc,hU⟩ := hA j
    obtain ⟨m,V,b,hb',hV⟩ := hB j
    obtain ⟨k,hk,hUV⟩ := finite_decay U V hL hR hd N
    obtain ⟨a,ha',h1⟩ := channel_bound P j ha
    obtain ⟨e,he,h2⟩ := channel_bound P j hb
    refine ⟨k+c*e+(a+c)*b,by positivity,?_⟩
    filter_upwards [h1,h2,hU,hV,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with h h1 h2 hU hV (hh : 0 < h) (hle : h < 1) z w hz hw
    apply ChannelError.replace_pair (ε := h ^ N) (a := a) (b := e) (c := c) (d := b) (k := k)
      (u := ∑ i, (U i).col h (Polar.actionPoint θ h z))
      (v := ∑ i, (V i).col h (Polar.actionPoint η h w))
      (pow_nonneg hh.le N)
      (pow_le_one₀ hh.le hle.le) (h1 z) (h2 w) hc
    · exact hU z hz
    · exact hV w hw
    · exact hUV h hh _ hz _ hw
  choose C hC hc using aux
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hC j,?_⟩
  filter_upwards [eventually_all.mpr hc] with h hh z w hz hw
  rw [← P.inner_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hh j z w hz hw)

theorem Local.separated (hA : Local P θ A L S (d+(d+1)))
    (hB : Local P η B R T (d+(d+1)))
    (ha : Polar.small 0 A) (hb : Polar.small 0 B)
    (hL : IsCompact L) (hR : IsCompact R) (hd : Disjoint S T) :
    Polar.Separated θ η A B L R :=
  hA.decay hB ha hb hL hR hd

end BerryTabor.Canonical.Transport
