module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import BerryTabor.RareAmbient
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


/-!
# Phase volume of localized Fourier windows

Each configuration chart has a nonnegative squared cutoff on phase
space. Projected to its momentum variable this weighted measure is a
constant times Lebesgue measure. Integration gives an exact upper count
for overlapping charts, using half-open lattice tiles and without
requiring regular values of any frozen symbol.
-/

noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Filter Set Topology
open Rare.Box (Point Label site)
open Batch (ambient)
open scoped ENNReal

variable {J X : Type} [Fintype J] [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} {a c r h : ℝ} {ν : J → ℝ} {H : X → ℝ} {q : J → Point d → ℝ}

/-- The weighted phase densities of a square partition of unity. -/
structure PhaseWeights (μ : Measure X) (ν : J → ℝ) (d : ℕ) where
  density : J → X → ℝ
  momentum : J → X → Point d
  nonneg : ∀ j x, 0 ≤ density j x
  partition : ∀ᵐ x ∂μ, ∑ j, density j x = 1
  projection : ∀ j (B : Set (Point d)), MeasurableSet B → volume B ≠ ⊤ →
    Integrable ((momentum j ⁻¹' B).indicator (density j)) μ ∧
      (∫ x, (momentum j ⁻¹' B).indicator (density j) x ∂μ) = volume.real B * ν j

namespace PhaseWeights

variable (W : PhaseWeights μ ν d)

/-- Frozen Hamiltonians approximate the true principal symbol on their
localization supports, for all bounded energies. -/
def Frozen (H : X → ℝ) (q : J → Point d → ℝ) (R δ : ℝ) : Prop :=
  ∀ j x, 0 < W.density j x → |q j (W.momentum j x)| ≤ R →
    |H x - q j (W.momentum j x)| ≤ δ

theorem volume_bound {D : Set X} (hD : MeasurableSet D) (hf : μ D ≠ ⊤)
    {B : J → Set (Point d)} (hB : ∀ j, MeasurableSet (B j))
    (hV : ∀ j, volume (B j) ≠ ⊤)
    (hin : ∀ j x, 0 < W.density j x → W.momentum j x ∈ B j → x ∈ D) :
    ∑ j, volume.real (B j) * ν j ≤ μ.real D := by
  let w (j : J) := (W.momentum j ⁻¹' B j).indicator (W.density j)
  have hw (j) : Integrable (w j) μ := (W.projection j _ (hB j) (hV j)).1
  have he (j) : (∫ x, w j x ∂μ) = volume.real (B j) * ν j :=
    (W.projection j _ (hB j) (hV j)).2
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun j _ => hw j)]
  have hi : Integrable (D.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_indicator_iff hD).mpr (integrableOn_const hf)
  refine (integral_mono_ae (integrable_finsetSum _ (fun j _ => hw j)) hi ?_).trans_eq ?_
  · filter_upwards [W.partition] with x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h,← hx]
      apply Finset.sum_le_sum
      intro j _
      exact indicator_le_self' (fun _ _ => W.nonneg _ _) _
    rw [indicator_of_notMem h]
    apply Finset.sum_nonpos
    intro j _
    by_cases hn : 0 < W.density j x
    · exact (indicator_of_notMem (show x ∉ W.momentum j ⁻¹' B j from
        fun hm => h (hin j x hn hm)) _).le
    exact (indicator_le_self' (fun _ _ => W.nonneg _ _) x).trans (not_lt.mp hn)
  rw [integral_indicator hD,setIntegral_const,smul_eq_mul,mul_one]

theorem frozen_tiles {f : Point d → ℝ} (hc : Continuous f)
    (hb : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (hr : 0 < r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Batch.Ambient.filled (f ⁻¹' Icc (a-r) (c+r)) h 0 ⊆
        f ⁻¹' Ioo (a-2*r) (c+2*r) := by
  let B := f ⁻¹' Icc (a-r) (c+r)
  have hB : Bornology.IsBounded B :=
    (hb _).subset (preimage_mono Icc_subset_Iic_self)
  have hk : IsCompact B := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.preimage hc,hB⟩
  have hi : B ⊆ f ⁻¹' Ioo (a-2*r) (c+2*r) :=
    preimage_mono (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨ε,hε,he⟩ := hk.exists_thickening_subset_open (isOpen_Ioo.preimage hc) hi
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hε)]
    with h (hh : 0 < h) (he' : h < ε)
  intro x hx
  obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp hx
  apply he
  rw [Metric.mem_thickening_iff]
  exact ⟨site 0 h k,(Batch.mem_ambient hB hh).mp hk,
    (dist_comm _ _).trans_lt ((Batch.Ambient.near hh hx').trans_lt he')⟩

def window (q : J → Point d → ℝ) (a c r h : ℝ) (j : J) :=
  ambient (q j ⁻¹' Icc (a-r) (c+r)) h 0

theorem lattice_count (hm : Measurable H)
    (hv : μ (H ⁻¹' Icc (a-3*r) (c+3*r)) ≠ ⊤)
    (hf : ∀ j, Continuous (q j)) (hb : ∀ j t, Bornology.IsBounded (q j ⁻¹' Iic t))
    (hr : 0 < r) (ho : W.Frozen H q (max |a| |c| + 2*r) r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * ∑ j, ((window q a c r h j).card : ℝ) * ν j ≤
      μ.real (H ⁻¹' Icc (a-3*r) (c+3*r)) := by
  have hs := eventually_all.mpr fun j => frozen_tiles (a := a) (c := c) (hf j) (hb j) hr
  filter_upwards [hs,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  let B (j) := Batch.Ambient.filled (q j ⁻¹' Icc (a-r) (c+r)) h 0
  have hB (j) : MeasurableSet (B j) := Batch.Ambient.measurable _ _ _
  have hV (j) : volume (B j) ≠ ⊤ :=
    ((hb j _).subset ((hh j).trans (preimage_mono (Ioo_subset_Icc_self.trans Icc_subset_Iic_self)))).measure_lt_top.ne
  have he (j) : volume.real (B j) = h^d * ((window q a c r h j).card : ℝ) :=
    Batch.Ambient.volume_eq _ hp _
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,← he]
  apply W.volume_bound (hm measurableSet_Icc) hv hB hV
  intro j x hx hx'
  obtain ⟨h₁,h₂⟩ := hh j hx'
  have hu : |q j (W.momentum j x)| ≤ max |a| |c| + 2*r :=
    abs_le.mpr ⟨by linarith [neg_le_abs a,le_max_left |a| |c|],
      by linarith [le_abs_self c,le_max_right |a| |c|]⟩
  obtain ⟨h₃,h₄⟩ := abs_le.mp (ho j x hx hu)
  exact ⟨by linarith, by linarith⟩

end PhaseWeights
end BerryTabor.Toroidal
