module

public import BerryTabor.UnityPhysicalClip

@[expose] public section


/-! # The cut symbol obeys all global joint estimates -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

variable {U K : Set (E d)} {χ : Plane.Cut (E d)}

namespace PhysicalClass


theorem derivatives_outside (a : ℝ → PhasePoint d → ℂ) {z : Left.Data d}
    (hx : z.2.1 ∉ tsupport χ.val) (n : ℕ) :
    iteratedFDeriv ℝ n (uncurry (outputSymbol χ a)) =ᶠ[𝓝 z] 0 := by
  have he := (vanish a hx).iteratedFDeriv ℝ n
  apply he.trans
  apply EventuallyEq.of_eq
  by_cases hn : n = 0
  · subst n
    funext w
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
  exact iteratedFDeriv_const_of_ne hn (0:ℂ)

theorem global (ha : PhysicalClass U a r) (ho : IsOpen U) (hχ : tsupport χ.val ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ JointBounds (outputSymbol χ a) δ r ∧
      ∀ n : ℕ, JointBounds.MomentumBound (outputSymbol χ a) δ r n := by
  obtain ⟨δ,hd,he⟩ := ha.estimates _ χ.compact hχ
  choose C hC hc using he
  have hh (t) (ht : t ∈ Icc 0 δ) (w : PhasePoint d) (hw : w.1 ∈ tsupport χ.val) :
      est a r (t,w) C := fun j ξ => hc j t ht _ hw ξ
  refine ⟨δ,hd,⟨ha.smooth_output ho hχ,fun n => ?_⟩,fun n => ?_⟩
  · obtain ⟨B,hB,hb⟩ := product_bound χ C hC n
    refine ⟨B,hB,fun t ht w => ?_⟩
    by_cases hw : w.1 ∈ tsupport χ.val
    · exact hb U (t,w) (uncurry a) _ ho (hχ hw) ha.smooth
        (fun j => (hh t ht w hw j w.2).1)
    rw [(derivatives_outside (z := (t,w)) a hw n).eq_of_nhds,Pi.zero_apply,norm_zero]
    exact mul_nonneg hB (symbolWeight_pos _ _).le
  · obtain ⟨B,hB,hb⟩ := ha.mixed_cut ho hχ C hC n
    refine ⟨B,hB,fun t ht w => ?_⟩
    by_cases hw : w.1 ∈ tsupport χ.val
    · exact hb (t,w) (hχ hw) (hh t ht w hw)
    rw [(derivatives_outside (z := (t,w)) a hw n).fderiv_eq (𝕜 := ℝ)]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (symbolWeight_pos _ _).le)
    intro u
    simpa using mul_nonneg (mul_nonneg hB (symbolWeight_pos (r-1) (coord d w.2)).le) (norm_nonneg u)

omit [BorelSpace M] in
theorem window (ha : PhysicalClass (P.chart W.i).e.target a r) :
    ClassicalEstimates W (outputSymbol W.outerCut a) r where
  positive := ha.positive
  elliptic := by
    obtain ⟨C,c,hC,hc,he⟩ := ha.elliptic _ W.ρ.compact (W.inner.trans W.outer)
    refine ⟨C,c,hC,hc,fun x hx ξ => ?_⟩
    simpa [outputSymbol,W.equal_one hx] using he x hx ξ
  uniform := ha.global (P.chart W.i).e.open_target (W.outer_supported.trans W.outer)

end PhysicalClass
end BerryTabor.Canonical.Unity
