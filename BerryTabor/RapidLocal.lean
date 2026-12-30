module

public import BerryTabor.RapidResponseCut

@[expose] public section


/-! # The unbounded torus theorem for germ-local angular rules -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open Compactification

variable {W : Set (Point (n+2))} {H : Batch.FunctionSpace d}

set_option maxHeartbeats 1500000 in
theorem local_prevalent (p : Recipe (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ A, Follows p H A → Limit A W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := Cube.supported_and (Cube.regular_on hW).prevalent
    (Cube.supported_all (fun z : ℕ × ℕ =>
      Compactification.prepared (rule (response p z.1 z.2)) hW))
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,fun A hf =>
    ShortLimit.limit ?_ (by omega)⟩,hk⟩
  intro hproper a b V hw
  obtain ⟨m,hm⟩ := mask_radius A
  obtain ⟨K,hK,hs'⟩ := A.support
  obtain ⟨c,r,hb,hc,hsK⟩ := exists_cover H hproper b
    (hK.union (χ (d := n+2) m).hasCompactSupport).isBounded
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ θ : Offset (n+2), ∀ i : Index (n+2),
      location θ h i ∉ Metric.ball 0 r →
        A.shortCoupling θ h (basis Unit (lattice (n+2)) i) = 0 :=
    Eventually.of_forall fun h θ i hx => hs' θ h i (fun h => hx (hsK (.inl h)))
  let G := cut c r H
  obtain ⟨hr,hq⟩ := (hp H hH).2 (c,m) c r
  have ht (q : ℚ) : Batch.Moving.On (W ∩ Metric.ball 0 r) ((rule A.recipe q).symbol G.val) := by
    rw [← rule_congr (hf.agree c hm (subset_union_right.trans hsK))]
    exact hq q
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
