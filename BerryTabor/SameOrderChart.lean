module

public import BerryTabor.SameOrderGain
public import BerryTabor.MatchingLocalFourierConfiguration

@[expose] public section


/-! # The physical domain gains the entire elliptic weight -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instFullCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instFullProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}


namespace Coordinate
variable (A : Coordinate m π μ d)

structure FullChart (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  symbol : Principal d
  same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = symbol.val t ξ
  full : ℝ → Label d → Point d → ℂ
  degree : ℕ
  order : SameOrder symbol full degree
  formula : A.Formula full P

namespace FullChart

variable {A} {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} (S : A.FullChart H P)
    [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,Model d) ∞ M]

theorem local_eq (f : A.Test) :
    ∃ (g : A.Test) (E : ℝ), 0 ≤ E ∧
      (∀ t, f.window.val t ≠ 0 → g.window.val t = 1) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : (P h).domain,
        ∃ y, Tested f.window (S.full h) h (g.op (v : Lp ℂ 2 m)) y ∧
          ‖y - f.op (P h v)‖ ≤ h*E * (‖(v:Lp ℂ 2 m)‖ + ‖P h v‖) := by
  obtain ⟨g,hg⟩ := f.outer
  obtain ⟨E,hE,he⟩ := S.formula f.window g.window
    (A.localize_smooth _ _ f.smooth) (A.supported _ _)
    (A.localize_smooth _ _ g.smooth) (A.supported _ _) hg
  exact ⟨g,E,hE,fun t ht => (hg t (subset_tsupport _ ht)).eq_of_nhds,he⟩

theorem graph (j : ℕ) (f : A.Test) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : (P h).domain,
      ∃ w, Diagonal (level S.symbol.weight j) h (f.op (v : Lp ℂ 2 m)) w ∧
        ‖w‖ ≤ B * (‖(v:Lp ℂ 2 m)‖ + ‖P h v‖) := by
  by_cases hj : S.degree ≤ j
  · obtain ⟨B,hB,hb⟩ := S.order.growth
    have hu (x) : level S.symbol.weight j x ≤ B :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (damp_pos zero_le_one x).le (damp_le zero_le_one _) hj)
        (S.symbol.pos x).le).trans (hb x)
    refine ⟨B,hB,.of_forall fun h v => ?_⟩
    obtain ⟨w,hw,hn⟩ := diagonal_bounded (fun x =>
      mul_nonneg (S.symbol.pos x).le (decay_pos j x).le) hB hu h (f.op (v:Lp ℂ 2 m))
    exact ⟨w,hw,hn.trans (mul_le_mul_of_nonneg_left
      ((f.contract _).trans (le_add_of_nonneg_right (norm_nonneg _))) hB)⟩
  obtain ⟨g,E,hE,hg,he⟩ := S.local_eq f
  obtain ⟨B,hB,hb⟩ := graph (j+1) g
  obtain ⟨D,hD,hd⟩ := S.order.gain j f.window (A.localize_smooth _ _ f.smooth)
  refine ⟨D*(2+B),by positivity,?_⟩
  filter_upwards [hd,he,hb,eventually_small zero_lt_one E] with h hh hf hw hu
  intro v
  obtain ⟨y,hy,hy'⟩ := hf v
  obtain ⟨w,hw,hw'⟩ := hw v
  obtain ⟨z,hz,hz'⟩ := hh hy hw
  change Diagonal _ h (f.window.op volume (g.window.op volume (A.pull _))) _ at hz
  rw [cutoff_nested hg] at hz
  refine ⟨z,hz,hz'.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  have h₁ := hy'.trans (mul_le_of_le_one_left
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hu)
  linarith only [h₁,hw',norm_le_norm_sub_add y (f.op (P h v)),g.contract (v:Lp ℂ 2 m),
    f.contract (P h v)]
termination_by S.degree - j

theorem equation (f : A.Test) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : (P h).domain,
      S.symbol.Equation h (f.op (v : Lp ℂ 2 m)) (f.op (P h v)) C
        (‖(v:Lp ℂ 2 m)‖ + ‖P h v‖) := by
  obtain ⟨g,E,hE,hg,he⟩ := S.local_eq f
  obtain ⟨B,hB,hb⟩ := S.graph 1 g
  obtain ⟨D,hD,hd⟩ := S.order.finish f.window (A.localize_smooth _ _ f.smooth)
  refine ⟨D*B+E+D,?_⟩
  filter_upwards [hd,he,hb,self_mem_nhdsWithin] with h hh hf hw (hp : 0 < h)
  intro v
  obtain ⟨y,hy,hy'⟩ := hf v
  obtain ⟨w,hw,hw'⟩ := hw v
  obtain ⟨z,t,hz,ht,ht'⟩ := hh hy hw
  change Diagonal _ h (f.window.op volume (g.window.op volume (A.pull _))) _ at hz
  change S.symbol.Matrix h (f.window.op volume (g.window.op volume (A.pull _))) _ at ht
  rw [cutoff_nested hg] at hz ht
  refine ⟨z,t,hz,ht,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub t y _).trans
  have ha := ht'.trans (mul_le_mul_of_nonneg_left (add_le_add_left hw' _) (by positivity))
  linarith only [ha,hy',mul_nonneg (show 0 ≤ h*(D*B+E) by positivity) (norm_nonneg z),
    mul_nonneg (show 0 ≤ h*D by positivity) (add_nonneg (norm_nonneg (v : Lp ℂ 2 m))
      (norm_nonneg (P h v)))]

end FullChart
end Coordinate
end BerryTabor.Toroidal.FourierLocal
