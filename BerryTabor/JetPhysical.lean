module

public import BerryTabor.JetBundle
public import BerryTabor.DivisionSelection

@[expose] public section


/-! # A local rule for the physical plane symbol before angular localization -/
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


def Leaves (tube : Set (E d) → Set X) (O : Set (E d)) (h : X → ℝ) (e : E d → ℝ) :=
  ∀ x ∈ O, ∀ z ∈ tube {x}, h z = e x

structure Quantization.Jets (O : Set (E d)) (k : ℕ) where
  maps : ∀ i ρ hi, Models (Z.formula i ρ hi) k
  localRule : ∀ i ρ hi t (e : E d → ℝ), Leaves tube O (H t) e →
    ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ Z.O i → (A.src i).physical w ∈ tube {x} →
      Flat (2*(2*forwardOrder d))
        (((maps i ρ hi).model (jet k (fun _ => e) () x)).val - (Z.formula i ρ hi t).val)
        (0,w)

namespace Quantization.Jets
variable {Z} (L : Z.Jets O k) (F : Selection C K O)

def packs (i : Fin F.n) : Pack d k T :=
  let p := F.parts i
  let G := Z.grid p
  (L.maps p.site.chart.i G.ρ G.supported).pack G

theorem actual (t : T) (i : Fin F.n) :
    part i (Pack.exactSymbol (L.packs F) t) = ((F.patch (Z.op t)).localRule i).b := rfl

theorem flatOn {t : T} {e : E d → ℝ} (he : Leaves tube O (H t) e)
    (x : E d) (hx : x ∈ (F.patch (Z.op t)).D) :
    (F.patch (Z.op t)).FlatAt
      (Pack.testSymbol (L.packs F) (jet k (fun _ => e) () x) -
        Pack.exactSymbol (L.packs F) t) x := by
  intro i y hy
  let p := F.parts i
  let G := Z.grid p
  let W := (F.patch (Z.op t)).atoms i
  let w := (W.q (W.G.z (y,x)),W.p (W.G.z (y,x)))
  have ht := W.geometric {x} (singleton_subset_iff.mpr hx) isCompact_singleton
    (y,x) hy (mem_singleton x)
  have ho : w.1 ∈ Z.O p.site.chart.i := by
    obtain ⟨a,ha,hh⟩ := p.site.chart.piece.inside (y,x) hy
    change C.q p.site.chart.i (p.site.chart.piece.patch.z (y,x)) ∈ _
    rw [ha]
    exact Z.contains _ a hh
  exact (L.maps _ G.ρ G.supported).flat G
    (L.localRule _ _ _ t e he x (F.inside hx) w ho ht)

end Quantization.Jets
end BerryTabor.Canonical.Unity
