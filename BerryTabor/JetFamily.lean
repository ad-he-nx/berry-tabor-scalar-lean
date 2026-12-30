module

public import BerryTabor.JetPhysical

@[expose] public section


/-! # One pair of prescriptions for the entire operator family -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal
open Maslov Maslov.Geometry Calibration Calibration.Configurations Transport Transport.Test
open scoped Distributions ContDiff
open Angular Division
variable {d n k : ℕ} {T : Type*}
variable {D K O : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {M X J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Cross.Partition m J d X} {tube : Set (E d) → Set X}
    {A : Sources C B tube}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
    (Z : Quantization A Q H)
open Polar (forwardOrder)


namespace Quantization
variable (F : Selection C K O) (ho : IsOpen O) (t u : T)

theorem gram_fixed :
    (F.patch (Z.op t)).physical.gram.symbol = (F.patch (Z.op u)).physical.gram.symbol := by
  let G := F.patch (Z.op t)
  let G' := F.patch (Z.op u)
  exact (G.physical.gram.mixed G.input_limited G.input_limited).rep.unique
    (G'.physical.gram.mixed G'.input_limited G'.input_limited).rep

theorem response_fixed {R : TopologicalSpace.Compacts (Left.Data d)} (b : Symbols F.n R) :
    (F.patch (Z.op t)).response b = (F.patch (Z.op u)).response b :=
  ((F.patch (Z.op t)).response_rep b).unique ((F.patch (Z.op u)).response_rep b)

theorem rule_ext {a b : OpenPrescription O k} (h : a.lowerOrder = b.lowerOrder) : a = b := by
  cases a; cases b; congr

theorem gram_rule_fixed :
    (F.patch (Z.op t)).gramRule ho = (F.patch (Z.op u)).gramRule ho := by
  apply rule_ext
  simp only [Polar.ProductPatch.gramRule,Polar.Parametric.Response.rule,Polar.Parametric.fixed,
    Z.gram_fixed F t u]

namespace Jets
variable {Z} (L : Z.Jets O k)

theorem energy_rule_fixed :
    (F.patch (Z.op t)).energyRule ho (Pack.smooth_tests (L.packs F)) =
      (F.patch (Z.op u)).energyRule ho (Pack.smooth_tests (L.packs F)) := by
  apply rule_ext
  simp only [Polar.ProductPatch.energyRule,Z.response_fixed F t u]

theorem principal {e : E d → ℝ} (he : Leaves tube O (H t) e) :
    (F.patch (Z.op t)).principal e := by
  intro x hx i
  let W := (F.patch (Z.op t)).atoms i
  change W.OnLeaf ((F.patch (Z.op t)).localRule i) x (e x)
  intro y hy _
  have hs : {x} ⊆ (F.patch (Z.op t)).D := singleton_subset_iff.mpr hx
  have hm := W.geometric {x} hs isCompact_singleton (y,x) hy (mem_singleton x)
  have he' := ((F.parts i).implements (Z.op t)).1 (W.q (W.G.z (y,x)),W.p (W.G.z (y,x)))
  change ((F.patch (Z.op t)).localRule i).b _ =
    (H t (W.U.physical _) : ℂ) * _ at he'
  rw [he x (F.inside hx) _ hm] at he'
  exact he'

theorem checks {e : E d → ℝ} (he : Leaves tube O (H t) e) :
    (F.patch (Z.op t)).physical.Checks e ((F.patch (Z.op u)).gramRule ho)
      ((F.patch (Z.op u)).energyRule ho (Pack.smooth_tests (L.packs F))) := by
  rw [Z.gram_rule_fixed F ho u t,energy_rule_fixed F ho u t L]
  exact (F.patch (Z.op t)).checks_jet ho (Pack.smooth_tests (L.packs F)) (Z.self t)
    (F.gram (Z.op t)) (principal F t he) (F.modelSpan (Z.op t)) (L.actual F t) (L.flatOn F he)

end Jets
end Quantization
end BerryTabor.Canonical.Unity
