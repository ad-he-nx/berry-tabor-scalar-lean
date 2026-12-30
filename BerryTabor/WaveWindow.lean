module

public import BerryTabor.WavePerturb
public import BerryTabor.MatchingWaveReadout
public import BerryTabor.ConcentrationEllipticVolume

@[expose] public section


/-! # Exact matching, with multiplicity, to a compact torus operator in a shifted band -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open scoped lp
open Compactification

namespace Lower
variable (A : Lower d) (θ : Offset d) {H : Batch.FunctionSpace d}
    {c r : ℕ} {S : SpectralBand} {h : ℝ}

theorem in_window (hb : b < c) (hH : H.val ⁻¹' Iic c ⊆ Metric.ball 0 r)
    (hk : ∀ i : Index d, location θ h i ∉ Metric.ball 0 r →
      A.coupling θ h (basis Unit (lattice d) i) = 0)
    (hs : Reads (A.operator (cut c r H).val θ h) S)
    (hj : S.J = Icc (a-c) (b-c)) :
    Enumerates (A.full H.val θ h) (Icc a b) (unshift c S.read) := by
  let G := cut c r H
  have hc := cut_compact c r H
  refine perturbed_readout (basis Unit (lattice d)) (H.val ∘ location θ h)
    (G.val ∘ location θ h) (A.coupling_sa θ h) ((A.implements θ G.smooth hc).sa h)
    (A.on_basis θ G.smooth hc h) ?_ hs ?_
  · intro t ht i
    by_cases hx : location θ h i ∈ Metric.ball 0 r
    · exact Or.inl (cut_eq c r H hx)
    have hu : H.val (location θ h i) > c := lt_of_not_ge (mt (@hH _) hx)
    have ht' := ht.2.trans_lt hb
    exact .inr ⟨(ht'.trans hu).ne', (show t-c < G.val (location θ h i) from
      (sub_neg.mpr ht').trans_le (cut_nonneg hH hx)).ne', hk i hx⟩
  · intro t
    rw [hj,mem_Icc,mem_Icc,sub_le_sub_iff_right,sub_le_sub_iff_right]

theorem covers (H : Batch.FunctionSpace d) (hH : ∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t))
    (b : ℝ) :
    ∃ c r : ℕ, b < c ∧ H.val ⁻¹' Iic c ⊆ Metric.ball 0 r ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ θ : Offset d, ∀ i : Index d, location θ h i ∉ Metric.ball 0 r →
        A.coupling θ h (basis Unit (lattice d) i) = 0 := by
  obtain ⟨K,hK,hs⟩ := A.support
  obtain ⟨c,r,hb,hc,hr⟩ := exists_cover H hH b hK.isBounded
  refine ⟨c,r,hb,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (hh' : h < 1)
  exact fun θ i hne => hs θ h ⟨hh.le,hh'.le⟩ i (mt (@hr _) hne)

end Lower
end BerryTabor.Toroidal
