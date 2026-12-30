module

public import BerryTabor.SelectRegular
public import BerryTabor.IntegralActions

@[expose] public section


/-! # The uncorrected quantization grid of a regular finite selection

Each label consists of the chart number and an element of its shifted
Euclidean integer lattice. Phase normalization uses its actual covolume.
-/
noncomputable section
namespace BerryTabor.Selection
open MeasureTheory Set Probe Filter Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    (B : Selection V O f)

structure Geometry where
  D : ℝ
  M : ℝ
  C : ℝ
  hD : 0 < D
  hM : 0 ≤ M
  hC : 0 ≤ C
  charts : Matching.Charts (Space (n+2)) (Fin B.m) volume D M C
  region : ∀ i, charts.region i = coord (n+2) ⁻¹' B.cell i
  g : Fin B.m → Space (n+2) → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (g i)
  compact : ∀ i, HasCompactSupport (g i)
  germ : ∀ i x, x ∈ charts.region i → g i =ᶠ[𝓝 x] f (B.κ i) ∘ coord (n+2)
  gradient : ∀ i x k, inner ℝ k (charts.ω i x) = fderiv ℝ (g i) x k

namespace Geometry
variable {B} (G : B.Geometry) (hf : ∀ j, ContDiff ℝ ∞ (f j))

lemma agree (i : Fin B.m) : EqOn (G.g i) (f (B.κ i) ∘ coord (n+2)) (G.charts.region i) :=
  fun x hx => (G.germ i x hx).eq_of_nhds

include hf in
lemma mass (s : Set ℝ) (hs : MeasurableSet s) (i : Fin B.m) :
    volume.real (G.charts.region i ∩ G.g i ⁻¹' s) /
        ZLattice.covolume (lattice (n+2)) volume =
      volume.real (B.cell i ∩ f (B.κ i) ⁻¹' s) := by
  have he : G.charts.region i ∩ G.g i ⁻¹' s =
      coord (n+2) ⁻¹' (B.cell i ∩ f (B.κ i) ⁻¹' s) := by
    rw [preimage_inter,← G.region]
    ext x
    simp only [mem_inter_iff, mem_preimage]
    exact and_congr_right fun hx => by rw [G.agree i hx]; rfl
  rw [he,IntegralActions.covolume, div_one]
  exact (IntegralActions.preserving _).measureReal_preimage
    (measurableSet_Icc.inter ((hf _).continuous.measurable hs)).nullMeasurableSet

variable (hp : V.Projects O f)
  (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)
  (θ : ℝ → Fin B.m → Space (n+2))

def model (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : V.Projects O f)
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)
    (θ : ℝ → Fin B.m → Space (n+2)) :
    ChartModel (n+2) V B.density where
  E := Space (n+2)
  dim := IntegralActions.dim _
  L := lattice _
  vol := volume
  J := Fin B.m
  D := G.D
  M := G.M
  C := G.C
  hD := G.hD
  hM := G.hM
  hC := G.hC
  charts := G.charts
  θ := θ
  H _ := G.g
  interior i x hx := by
    rw [G.agree i hx]
    rw [G.region] at hx
    exact (B.sub i hx).2
  projection s hs := by
    rw [B.projected hf s hs]
    exact Finset.sum_congr rfl fun i _ => (G.mass hf s hs i).symm
  contained s hs := by
    refine le_trans (le_of_eq ?_) (B.contained hp hf hne s hs)
    exact Finset.sum_congr rfl fun i _ => G.mass hf s hs i

def coordinates : (G.model hf hp hne θ).BoxCoordinates B.F B.L where
  j := Equiv.refl _
  e := coord _
  lattice := IntegralActions.member
  region k x := Set.ext_iff.mp (G.region k) x

end Geometry
end BerryTabor.Selection
