module

public import BerryTabor.RareRapidPhysical
public import BerryTabor.PacketUpper

@[expose] public section


/-! # The process limit from an upper count and a local comparison -/
open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor

open Rare.Box (Point partial₀)
open Probe Selection Toroidal


namespace ActionAtlas

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (S : ℝ → SpectralBand)

theorem upper_conclusion (hr : A.regular u) (ht : A.Tested (fun q j => RapidModes.rule (RapidModes.physicalRecipe p j) q) u)
    (hp : V.Projects A.O (A.action u)) (hband : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b)
    (hu : UpperWeyl (n+2) S V.mass) (hcomp : A.LocalComparison p u V S) :
    V.Conclusion (n+2) S := by
  have hc := A.charts_of_local p u V S hcomp
  have hd : 0 < n+2 := by omega
  have ha := hp.ac (A.smooth u) (A.nonzero u hr)
  let W := V.cumulative ha
  have hm : W.band.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom ha,V.top,add_sub_cancel_left]
  refine V.conclusion_of_weak ha (poisson_of_upper hd W.physical
    (hm.symm ▸ hu) ?_).weak
  intro ε hε
  obtain ⟨B,hpos,hB⟩ := select_nonempty A.opened (A.smooth u) hr hp hε
  obtain ⟨θ,hD⟩ := hc hp hr B hpos
  let G := (B.geometry (A.smooth u)).some
  let D := B.compactCharts p (A.smooth u) θ
  let Z := D.realize (A.smooth u) hp (A.nonzero u hr) hpos hD
  let Y := G.model (A.smooth u) hp (A.nonzero u hr) Z.θ
  obtain ⟨q,hq,hsmall⟩ := exists_rat_btwn (Y.threshold_pos hd hε)
  have he := ht B.m B.L B.κ B.F q B.pos B.rat (fun i => (B.sub i).trans inter_subset_left) B.sep
  have hn := Z.M.normal_forms hd hε hband Z.egorov hq hsmall
  refine ⟨_,B.density,Z.rational hq he,V.dominates ha Y.contained_volume,hm.symm ▸ hB,?_⟩
  rw [hm]
  exact (Z.M.effective hq).sites hd hε hn hB

end ActionAtlas
end BerryTabor
