module

public import BerryTabor.SectorCharacters
public import BerryTabor.ConcentrationJetCountable

@[expose] public section


/-! # The rescaled semiclassical parameter and the fixed local rule -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


def rescale (T : Jet.Rule d) (N : ℕ) : Jet.Rule d where
  R f t x := (N:ℝ)⁻¹ * T.R f (t * (N:ℝ)⁻¹) x
  germ he _ := congrArg _ (T.germ he _)
  family hf ha hb := (Cube.Family.constant contDiff_const).mul
    (T.family hf (ha.mul (Cube.Family.constant contDiff_const)) hb)

omit [NeZero N] in
theorem symbol_scale (T : Jet.Rule d) (H : Point d → ℝ) (t : ℝ) :
    (rescale T N).symbol H t = T.symbol H (t * (N:ℝ)⁻¹) := by
  ext x
  simp [rescale, Jet.Rule.symbol, mul_assoc]

def twist (N : ℕ) (u : Point d) (r : Label d) : Point d :=
  fun i => ((r i : ℝ) + u i) / (N:ℝ)

theorem site_scale (h : ℝ) (u : Point d) (r k : Label d) :
    site (twist N u r) (h*N) k = site u h (coset N r k) := by
  funext i
  change h * N * ((k i:ℝ) + ((r i:ℝ) + u i) / N) =
    h * ((((N:ℤ)*k i+r i:ℤ) : ℝ) + u i)
  push_cast
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring


theorem scale_to_zero {c : ℝ} (hc : 0 < c) : Tendsto (fun h => h*c) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const c
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact mul_pos hh hc

end BerryTabor.Sector
