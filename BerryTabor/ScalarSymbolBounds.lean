module

public import BerryTabor.ScalarSymbolSum

@[expose] public section


/-! # The uniform estimates for the full symbol and its first difference -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {C : Coefficients P k N} {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace UniformSymbol

theorem bounds (hr : 0 < r)
    (hel : ∃ A c : ℝ, 0 < A ∧ 0 ≤ c ∧
      ∀ x ∈ tsupport W.ρ.val, ∀ ξ,
        symbolWeight r (coord d ξ) ≤ A * ((a 0 (x,ξ)).re + c))
    (ha : UniformSymbol r (fun _ => a 0)) (hb : UniformSymbol r b)
    (he : ∀ᶠ h : ℝ in 𝓝[≥] 0, a h = a 0 + (h:ℂ) • b h) :
    Bounds W a r := by
  have hc : UniformSymbol r a := by
    refine (ha.add (hb.power 1)).congr ?_
    filter_upwards [he] with h hh
    rw [Pi.add_apply,pow_one]
    exact hh.symm
  refine ⟨hr,hel,hc.smooth,?_,?_,?_⟩
  · intro n
    obtain ⟨A,hA,hp⟩ := hc.estimate n
    exact ⟨A,hA,hp.mono fun _ hh i hi ξ y => ((hh i hi y).2 ξ).1⟩
  · intro n
    obtain ⟨A,hA,hp⟩ := hc.estimate n
    exact ⟨A,hA,hp.mono fun _ hh i hi y => ⟨(hh i hi y).1,fun ξ => ((hh i hi y).2 ξ).2⟩⟩
  intro n
  obtain ⟨A,hA,hp⟩ := hb.estimate n
  refine ⟨A,hA,?_⟩
  have hu : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  filter_upwards [he.filter_mono hu,hp.filter_mono hu,hb.smooth.filter_mono hu,
    self_mem_nhdsWithin] with h hh h₁ hs (ht : 0 < h)
  intro i hi ξ y
  have hd : coordinates a h ξ - coordinates a 0 ξ = (h:ℂ) • coordinates b h ξ := by
    funext z
    simp [coordinates,hh]
  rw [hd,iteratedFDeriv_const_smul_apply ((coord_smooth hs ξ).of_le (by simp)).contDiffAt,
    norm_smul,Complex.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left ((h₁ i hi y).2 ξ).1 ht.le

end UniformSymbol
end BerryTabor.Canonical.Unity
