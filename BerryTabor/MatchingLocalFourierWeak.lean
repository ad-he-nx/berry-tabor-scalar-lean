module

public import BerryTabor.MatchingLocalFourierCoordinate
public import BerryTabor.MatchingLocalFourierGain

@[expose] public section


/-!
# Weak local equations on a measured closed manifold

We test the physical operator between arbitrary nested smooth coordinate
cutoffs. Beside ordinary symbol estimates the only analytic input is
equality of Fourier coefficients up to an L² error of size O(h).
No Sobolev inclusion of the physical operator domain is assumed.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instWeakCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instWeakProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}


namespace Coordinate
variable (A : Coordinate m π μ d)

structure Test where
  cut : SquareCut M
  smooth : ContMDiff 𝓘(ℝ,Model d) 𝓘(ℝ) ∞ cut.val
  supported : tsupport cut.val ⊆ A.image

namespace Test
variable {A} (f : A.Test)

def window := A.localize f.cut f.supported

def op : Lp ℂ 2 m →L[ℂ] Vec d := (f.window.op volume).comp A.pull

theorem contract (v : Lp ℂ 2 m) : ‖f.op v‖ ≤ ‖v‖ :=
  (cutoff_contract f.window (A.pull v)).trans
    ((A.pull.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) A.pull_bound))

theorem outer [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,Model d) ∞ M] :
    ∃ g : A.Test, ∀ t ∈ tsupport f.window.val, g.window.val =ᶠ[𝓝 t] 1 := by
  obtain ⟨ψ,hψ,hψ',hψ''⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Model d) (n := ⊤)
      A.open_image.isClosed_compl (isClosed_tsupport f.cut.val)
      (disjoint_left.mpr fun _ h h' => h (f.supported h'))
  let b : SquareCut M := ⟨ψ,ψ.contMDiff.continuous.measurable,fun x => by
    rw [abs_of_nonneg (hψ'' x).1]; exact (hψ'' x).2⟩
  have hb : tsupport b.val ⊆ A.image := by
    intro x hx
    by_contra he
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (show (ψ : M → ℝ) =ᶠ[𝓝 x] 0 from hψ.filter_mono
        (nhds_le_nhdsSet (show x ∈ A.imageᶜ from he))) hx
  exact ⟨⟨b,ψ.contMDiff,hb⟩,A.localize_nested f.cut b f.supported hb
    (fun _ hx => hψ'.filter_mono (nhds_le_nhdsSet hx))⟩

end Test

def channelOp (f : SquareCut (Angle d)) : Lp ℂ 2 m →L[ℂ] Vec d :=
  (f.op volume).comp A.pull

/-- Weak ordinary left quantization on a coordinate patch. The discrepancy
includes the off-chart smooth kernel. -/
def Formula (a : ℝ → Label d → Point d → ℂ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ f g : SquareCut (Angle d),
    ContDiff ℝ ∞ (f.val ∘ project) → tsupport f.val ⊆ A.domain →
    ContDiff ℝ ∞ (g.val ∘ project) → tsupport g.val ⊆ A.domain →
    (∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : (P h).domain,
      ∃ y, Tested f (a h) h (A.channelOp g (v : Lp ℂ 2 m)) y ∧
        ‖y - A.channelOp f (P h v)‖ ≤ h*E * (‖(v:Lp ℂ 2 m)‖ + ‖P h v‖)

structure WeakChart (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  symbol : Principal d
  same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = symbol.val t ξ
  full : ℝ → Label d → Point d → ℂ
  degree : ℕ
  order : Order symbol full degree
  formula : A.Formula full P

namespace WeakChart

variable {A} {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} (S : A.WeakChart H P)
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
  refine ⟨D*B+E,?_⟩
  filter_upwards [hd,he,hb,self_mem_nhdsWithin] with h hh hf hw (hp : 0 < h)
  intro v
  obtain ⟨y,hy,hy'⟩ := hf v
  obtain ⟨w,hw,hw'⟩ := hw v
  obtain ⟨z,t,hz,ht,ht'⟩ := hh hy hw
  change Diagonal _ h (f.window.op volume (g.window.op volume (A.pull _))) _ at hz
  change S.symbol.Matrix h (f.window.op volume (g.window.op volume (A.pull _))) _ at ht
  rw [cutoff_nested hg] at hz ht
  refine ⟨z,t,hz,ht,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub t y _).trans
    ((add_le_add (ht'.trans (mul_le_mul_of_nonneg_left hw' (by positivity))) hy').trans ?_)
  linarith only [mul_nonneg (show 0 ≤ h*(D*B+E) by positivity) (norm_nonneg z)]

end WeakChart
end Coordinate
end BerryTabor.Toroidal.FourierLocal
