module

public import BerryTabor.WavePolynomial
public import BerryTabor.ConcentrationWeylQuant

@[expose] public section


/-! # The finite-mode coupling is supported in a fixed bounded action set -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open scoped lp

abbrev Index (d : ℕ) := Unit × lattice d

def location (θ : Offset d) (h : ℝ) (i : Index d) : Point d :=
  coord d (h • ((i.2 : Space d) + θ h i.1))

lemma quant_support {a : Modes Unit (Space d) (lattice d)} (ha : Nice a) :
    ∃ K : Set (Point d), IsCompact K ∧ ∀ θ : Offset d, ∀ h ∈ Icc (0:ℝ) 1, ∀ i : Index d,
      location θ h i ∉ K → quant θ h a (basis Unit (lattice d) i) = 0 := by
  obtain ⟨s,hs⟩ := ha.finite
  let g (k : lattice d) (z : Space d × ℝ) :=
    coord d (z.1 - (z.2/2) • (k:Space d))
  let C (k : lattice d) := g k '' (tsupport (mode a k ()) ×ˢ Icc (0:ℝ) 1)
  have hc (k : lattice d) : IsCompact (C k) :=
    (((ha.good k).compact ()).prod isCompact_Icc).image (by unfold g; fun_prop)
  refine ⟨⋃ k ∈ s, C k,s.finite_toSet.isCompact_biUnion (fun k _ => hc k),?_⟩
  rintro θ h hh ⟨j,n⟩ hsite
  rw [quant_supported θ h hs,sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  change wave θ h k (mode a k) (e j n) = 0
  rw [wave_apply _ _ _ (ha.good k).bounded]
  have hz : mode a k j (mid θ h k j n) = 0 := by
    by_contra hn
    apply hsite
    refine mem_iUnion₂.mpr ⟨k,hk,(mid θ h k j n,h),⟨subset_tsupport _ hn,hh⟩,?_⟩
    simp [g,mid,location]
  rw [hz,zero_smul]

namespace Lower
variable (A : Lower d) (θ : Offset d)

def coupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • quant θ h (A.a i)

lemma support : ∃ K : Set (Point d), IsCompact K ∧
    ∀ θ : Offset d, ∀ h ∈ Icc (0:ℝ) 1, ∀ i : Index d,
      location θ h i ∉ K → A.coupling θ h (basis Unit (lattice d) i) = 0 := by
  choose C hc hh using fun j => quant_support (A.nice j)
  let s := Finset.Ico 1 (order d)
  refine ⟨⋃ j ∈ s, C j,s.finite_toSet.isCompact_biUnion (fun j _ => hc j),?_⟩
  intro u h ht i hx
  rw [coupling,sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hn : location u h i ∉ C j := fun he => hx (mem_iUnion₂.mpr ⟨j,hj,he⟩)
  rw [smul_apply,hh j u h ht i hn,smul_zero]

end Lower
end BerryTabor.Toroidal
