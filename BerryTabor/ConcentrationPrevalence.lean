module

public import BerryTabor.ConcentrationRegular
public import BerryTabor.ConcentrationSmall
public import BerryTabor.Prevalence

@[expose] public section


/-!
# The explicit probe in the prevalence reduction

One realization space serves all rational intervals, accepted collections
of charts, and mesh points. The remaining analytic requirements are made
explicit as estimates on the local rules and geometric interpolation.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Probe

def probability (d : ℕ) : ProbabilityMeasure (Draw d) := ⟨draws d,inferInstance⟩

namespace Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} (A : Atlas (n+2) E) (N : ℕ) (D : Candidates (Draw (n+2)))

/-- The model at each h uses local rules on retained lattice labels.
The actual estimates for conditional first and second moments must still
be supplied, as must the comparison to all labels at nearby h. -/
def LocalEstimates : Prop :=
  ∀ k, ∃ (charts : Finset ℕ) (B : ℝ)
    (T : ∀ h : ℝ, Sites A charts (dyadicScale h)), charts.Nonempty ∧ 0 < B ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, (T h).Lattice B h) ∧
    (∀ᵐ ξ ∂draws (n+2), D.good k ξ →
      MeshCoupled (n+2) (D.X k ξ) (fun h => (T h).full N (dyadic_pos N) ξ) ∧
      ∀ (l u : ℚ) (hlu : (l:ℝ) < u), Nonempty (Rare.Scale.Estimates
        (Band.physical hlu) (D.r k ξ).r n
        (fun h => ((T h).exposure N (dyadic_pos N)).realized ξ)))

theorem blocks (he : A.LocalEstimates N D) : D.Blocks (draws (n+2)) n := by
  intro k
  obtain ⟨charts,B,T,hc,hB,hgrid,hh⟩ := he k
  have hp : 0 < charts.card := Finset.card_pos.mpr hc
  refine ⟨fun h => (T h).exposure N (dyadic_pos N), charts.card, (3*B)^(n+2),
    2*(n+2), by positivity, by positivity, by omega, ?_, ?_⟩
  · filter_upwards [hgrid,Sites.dyadic_small hB 2,dyadicScale_tendsto.eventually
      (eventually_gt_atTop 0),self_mem_nhdsWithin] with h hg hs hj h₀
    exact (T h).sizes N (dyadic_pos N) hj h₀ hs hg
  · filter_upwards [hh] with ξ hξ
    intro hg
    obtain ⟨⟨M,K,hM,he⟩,hb⟩ := hξ hg
    refine ⟨⟨M,K,hM,fun η hη => ?_⟩, hb⟩
    filter_upwards [he η hη, (dyadicScale_tendsto.comp (meshPoint_tendsto (n+2))).eventually
        (eventually_ge_atTop 2)] with h hh hj
    rw [(T _).sample_eq N (dyadic_pos N) hj]
    exact hh

open Jets
open scoped ContDiff

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Prevalence under the analytic obligations. Only one fixed probe family
is used, independently of the background. The sections describe normalized
action coordinates. Membership of the Borel regularity set is reduced to
the almost everywhere action jet conditions. -/
theorem prevalent (shift : H → Variation E → H) (hshift : ∀ u, Continuous (shift u))
    (Q : Problem H) (C : Candidates H) (R : RegularSet Q C n)
    (hm : C.Observable (n+2)) (L : ∀ i, Section (A i))
    (base : H → ℕ → Action (n+2) → ℝ)
    (hs : ∀ u i, ContDiff ℝ ∞ (base u i))
    (hreg : ∀ (u : H) (v : Variation E),
      (∀ i, ∀ᵐ x ∂volume.restrict (L i).domain,
        Regular (fun y => base u i y + v.val ((L i).lift y)) x) → shift u v ∈ R.carrier)
    (hlocal : ∀ N u, A.LocalEstimates N (C.pull (shift u ∘ A.probe N))) :
    Prevalent shift (Q.goal (n+2)) := by
  apply prevalent_of_charts shift hshift (probability (n+2)) Q C R hm
  intro U hU
  obtain ⟨N,hN⟩ := A.probe_small hU
  refine ⟨A.probe N,A.probe_continuous N,hN,fun u => ⟨?_,?_⟩⟩
  · exact (A.regular_all N (dyadic_pos N) L (base u) (hs u)).mono
      (fun ξ hξ => hreg u (A.probe N ξ) hξ)
  · exact A.blocks N _ (hlocal N u)

end Atlas
end BerryTabor.Probe
