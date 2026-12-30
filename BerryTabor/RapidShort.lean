module

public import BerryTabor.RapidCompact

@[expose] public section


/-! # The Poisson process for self-adjoint torus operators with interacting modes

The short operator is an unbounded Fourier multiplier plus a fixed
Hermitian truncation of a rapidly decreasing Fourier series in the angle variables, with smooth
compactly supported coefficients in action variables. The shift is arbitrary.
The law uses the full physical sublevel volume of the uncut principal symbol.
-/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open scoped lp
open Compactification

variable {W : Set (Point (n+2))}

def ShortLimit (A : Lower d) (W : Set (Point d)) (f : Point d → ℝ) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      (∀ h, IsSelfAdjoint (A.shortFull f θ h)) ∧
      (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.shortFull f θ h) (Icc a b) (X h)) ∧
      ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.shortFull f θ h) (Icc a b) (Y h)) →
        Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

set_option maxHeartbeats 1300000 in
theorem short_prevalent (A : Lower (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ ShortLimit A W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := Cube.supported_and (Cube.regular_on hW).prevalent
    (Compactification.prepared (rule A.recipe) hW)
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro hproper a b V hw
  obtain ⟨c,r,hb,hc,hs⟩ := A.covers H hproper b
  let G := cut c r H
  obtain ⟨hr,ht⟩ := (hp H hH).2 c r
  have hz : (0:ℝ) ∉ Icc (a-c) (b-c) := fun h => (sub_neg.mpr hb).not_ge h.2
  obtain ⟨hν',hL⟩ := compact A (hW.inter Metric.isOpen_ball) G.smooth
    (cut_compact c r H) hr ht (window V hb hc) hz (band_subset hb hc hw)
  have hν := Compactification.ac V hb hc hν'
  refine ⟨hν,fun θ => ⟨A.shortSA θ H.val,?_⟩⟩
  obtain ⟨_,⟨S,hS⟩,hlim⟩ := hL θ
  have hread : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Enumerates (A.shortFull H.val θ h) (Icc a b) (unshift c (S h).read) := by
    filter_upwards [hS,hs] with h hh hsup
    exact A.in_window θ hb hc (hsup θ) hh.2 hh.1
  refine ⟨⟨_,hread⟩,fun Y hY => (hlim S hS).congr' ?_⟩
  filter_upwards [hread,hY] with h hX hZ
  exact (absolute_eq V hb hc hν hν' (Y := (S h).read) hZ.1
    (fun t => (hZ.unique hX t).trans (unshift_multiplicity _ _ _)) _).symm

end BerryTabor.Toroidal.RapidModes
