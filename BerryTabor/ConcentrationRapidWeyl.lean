module

public import BerryTabor.ConcentrationRapidStar
public import BerryTabor.ConcentrationWeylToroidal

@[expose] public section


/-!
# Weyl count for rapid angular coefficients

All positive orders have combined norm O(h). For the macroscopic
count one can thus use the first-order finite-mode expansion with the
scalar principal symbol as its only coefficient.
-/

noncomputable section

namespace BerryTabor.Weyl

open Symbol Filter MeasureTheory Set Topology IntegralActions Toroidal
open Rare.Box (Point Label site)
open scoped Classical

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] {θ : ℝ → J → E}
    {K : ℕ} {p : ℕ → Modes J E L} {Q : Family (Op J L)}

theorem rapid_leading (hK : 0 < K) (hp : RapidModes.Represents θ K Q p) :
    Remainder 1 (Q - fun h => quant θ h (p 0)) := by
  let f (i : ℕ) := liftPower i (fun h => quant θ h (p i))
  have hs : Remainder 1 (∑ i ∈ (Finset.range K).erase 0, f i) := by
    refine Remainder.sum _ fun i hi => ?_
    have hn := (Finset.mem_erase.mp hi).1
    exact (lift_order i (RapidModes.quant_bound θ (hp.nice i))).weaken (by omega)
  have he : expand θ K p = (fun h => quant θ h (p 0)) + ∑ i ∈ (Finset.range K).erase 0, f i := by
    rw [expand_sum,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hK)]
    congr 1
    funext h
    simp [liftPower]
  have hh := hp.error.weaken (show 1 ≤ K from hK)
  rw [he,← sub_sub] at hh
  simpa only [sub_add_cancel] using hh.add hs

variable {d : ℕ} {a b δ : ℝ} {H : Point d → ℝ} {S : ℝ → SpectralBand}
    {θ : ℝ → Unit → Space d}
    {p : ℕ → Modes Unit (Space d) (lattice d)}
    {Q : Family (Op Unit (lattice d))}

theorem rapid (hc : Continuous H) (hab : a < b)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume)
    (hz : 0 ∉ Icc a b)
    (hK : 0 < K) (hp : RapidModes.Represents θ K Q p)
    (h₀ : p 0 = Symbol.principal (fun _ x => H (coord d x)) (lattice d))
    (hsa : ∀ h, IsSelfAdjoint (Q h))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Reads (Q h) (S h)) :
    Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) := by
  have hn : Nice (p 0) := by
    refine ⟨(hp.nice 0).good,{0},fun k hk => ?_⟩
    rw [h₀]
    have hne : (k : Space d) ≠ 0 := fun h => hk (Finset.mem_singleton.mpr (Subtype.ext h))
    funext j x
    simp [mode,Symbol.principal,hne]
  have hr : Represents θ 1 Q (mono 1 0 (p 0)) := by
    apply (basic_rep θ 1 0 hn).perturb
    have he : basic θ 0 (p 0) = fun h => quant θ h (p 0) := by
      funext h
      simp [basic,liftPower]
    rw [he]
    exact rapid_leading hK hp
  exact toroidal_compact hc hab hac hz zero_lt_one hr (by simp [mono,h₀]) hsa hJ hs

end BerryTabor.Weyl
