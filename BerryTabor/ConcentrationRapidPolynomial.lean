module

public import BerryTabor.ConcentrationRapidWeyl
public import BerryTabor.ConcentrationRapidCompact

@[expose] public section


/-!
# Weyl count for a full angular torus symbol

A Hermitian polynomial in the semiclassical parameter with compact
smooth rapidly decreasing angular coefficients defines a bounded self-adjoint operator
at each h. A readout exists on every band excluding zero, and every such
readout has the stated Weyl limit. No spectral basis needs to be given.
-/

noncomputable section

namespace BerryTabor.Weyl

open Symbol Filter MeasureTheory Set Topology IntegralActions Toroidal
open Rare.Box (Point Label site)

variable {d K : ℕ} {a b : ℝ} {H : Point d → ℝ}
    (θ : ℝ → Unit → Space d)
    {p : ℕ → Modes Unit (Space d) (lattice d)}

theorem rapid_polynomial (hc : Continuous H) (hab : a < b)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume)
    (hz : 0 ∉ Icc a b) (hK : 0 < K) (hp : ∀ i, RapidModes (p i))
    (hu : ∀ i, RapidModes.Uniform (p i))
    (h₀ : p 0 = Symbol.principal (fun _ x => H (coord d x)) (lattice d))
    (hsa : ∀ i, adj (p i) = p i) :
    (∃ S : ℝ → SpectralBand, ∀ h : ℝ, 0 < h →
      (S h).J = Icc a b ∧ Reads (expand θ K p h) (S h)) ∧
    ∀ S : ℝ → SpectralBand, (∀ᶠ h : ℝ in 𝓝[>] 0,
      (S h).J = Icc a b ∧ Reads (expand θ K p h) (S h)) →
      Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) := by
  have hs : ∀ h, IsSelfAdjoint (expand θ K p h) := by
    intro h
    have hh := RapidModes.expand_star θ K hp
    simp_rw [hsa] at hh
    exact congrFun hh h
  constructor
  · have hh (h : ℝ) : ∃ S : SpectralBand, 0 < h →
        S.J = Icc a b ∧ Reads (expand θ K p h) S := by
      by_cases hh : 0 < h
      · obtain ⟨S,hS⟩ := RapidModes.compact_reads (RapidModes.compact_expand θ hh.ne' K hp) (hs h) isClosed_Icc hz
        exact ⟨S,fun _ => hS⟩
      exact ⟨⟨Empty,Empty.elim,∅,∅,fun x => nomatch x⟩,fun h => (hh h).elim⟩
    exact Classical.skolem.mp hh
  intro S hS
  let q (i : ℕ) := if i < K then p i else 0
  have he : expand θ K p = expand θ K q := by
    funext h
    exact Finset.sum_congr rfl fun i hi => by rw [show q i = p i from
        ite_eq_left (Finset.mem_range.mp hi)]
  have hr : RapidModes.Represents θ K (expand θ K p) q := by
    refine ⟨fun i => ?_,fun i => ?_,fun i hi => ite_eq_right (not_lt.mpr hi),?_⟩
    · unfold q
      split
      · exact hp i
      exact RapidModes.zero
    · unfold q
      split
      · exact hu i
      exact RapidModes.Uniform.zero
    rw [he,sub_self]
    exact Remainder.zero
  exact rapid hc hab hac hz hK hr (by simp [q,hK,h₀]) hs
    (hS.mono fun _ h => h.1) (hS.mono fun _ h => h.2)

end BerryTabor.Weyl


