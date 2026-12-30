module

public import BerryTabor.ScalarAsymptotic

@[expose] public section


/-! # Cutting the raw asymptotic expansion and factoring its first power of h -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {C : Coefficients P k N} {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace Coefficients.ExpansionAt
variable (ha : C.ExpansionAt W.i f a b r)
include ha

theorem principal_order : UniformSymbol r (fun _ => leading W f) :=
  ha.principal W.outerCut (W.outer_supported.trans W.outer)

theorem term_order (j : Fin N) : UniformSymbol r (fun _ => C.term W f j) :=
  ha.rest j W.outerCut (W.outer_supported.trans W.outer)

theorem residual_order : UniformSymbol r (outputSymbol W.outerCut b) :=
  ha.residual W.outerCut (W.outer_supported.trans W.outer)

theorem growth : C.Growth W f :=
  ⟨ha.principal_order.constant,fun j => (ha.term_order j).constant⟩

theorem localized :
    ∀ᶠ h : ℝ in 𝓝[≥] 0, ∀ w,
      outputSymbol W.outerCut a h w =
        C.polynomial W f (h,w) + (h:ℂ)^(N+1)*outputSymbol W.outerCut b h w := by
  filter_upwards [ha.expansion] with h hh
  intro w
  by_cases hw : w.1 ∈ tsupport W.outerCut.val
  · rw [outputSymbol,hh _ (W.outer (W.outer_supported hw)),mul_add,mul_add,Finset.mul_sum]
    unfold polynomial
    have hu : ∀ j : Fin N, (W.outerCut.val w.1:ℂ) * ((h:ℂ)^(j.val+1)*C.raw W.i f j w) =
        (h:ℂ)^(j.val+1) * C.term W f j w := fun j => mul_left_comm _ _ _
    simp only [hu,leading,chartTop,outputSymbol]
    ring_nf
  simp [outputSymbol,polynomial,leading,term,image_eq_zero_of_notMem_tsupport hw]

theorem initial : outputSymbol W.outerCut a 0 = leading W f := by
  funext w
  have he := (mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Ici 0 from self_mem_Ici) ha.localized) w
  simpa [polynomial] using he

theorem factor :
    ∃ B, UniformSymbol r B ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0, outputSymbol W.outerCut a h =
      leading W f + (h:ℂ) • B h := by
  let R (h : ℝ) := (h:ℂ)^N • outputSymbol W.outerCut b h
  let U (j : Fin N) (h : ℝ) := (h:ℂ)^j.val • C.term W f j
  refine ⟨R + ∑ j : Fin N, U j,
    (ha.residual_order.power N).add_sum _ (fun j => (ha.term_order j).power j.val),?_⟩
  filter_upwards [ha.localized] with h hh
  funext w
  simp only [hh w,polynomial,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,R,U,
    mul_add,Finset.mul_sum,pow_succ']
  ring_nf

end Coefficients.ExpansionAt
end BerryTabor.Canonical.Unity
