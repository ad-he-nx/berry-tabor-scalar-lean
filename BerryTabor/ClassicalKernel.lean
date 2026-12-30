module

public import BerryTabor.UnityQuantizationTest

@[expose] public section


/-!
# A smoothing-kernel criterion for local quantization

The remainder is given pointwise by a kernel from the input chart to the physical
manifold. Only the values of the kernel on the input support matter. Uniform rapid
decay there implies the required Hilbert-space estimate by Cauchy–Schwarz twice.
-/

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

namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


open scoped ComplexConjugate
variable {i : I}

/-- In a chart the single uncut left symbol represents the physical operator on
smooth tests up to a rapidly decreasing kernel. Both the decay constants and the
kernel may depend on the nested pair of cutoffs, but not on the input test. -/
def KernelTest (P : CotangentAtlas m d X I) (i : I)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (a : ℝ → PhasePoint d → ℂ) :=
  ∀ ρ χ : Plane.Cut (E d), tsupport χ.val ⊆ (P.chart i).e.target →
    (∀ x ∈ tsupport ρ.val, χ.val =ᶠ[𝓝 x] 1) →
    ∃ R : ℝ → M × E d → ℂ,
      (∀ s : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ x : M, ∀ y ∈ tsupport ρ.val, ‖R h (x,y)‖ ≤ D * h^s) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, Measurable (R h) ∧
        ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport ρ.val →
          ∃ (hi : MemLp (Plane.Tail.action (outputSymbol χ a h) h u) 2 volume)
            (v : (q h).domain),
            (v : Lp ℂ 2 m) = (P.raw i).insert (u.toLp 2) ∧
            ∀ᵐ x ∂m, (q h v - (P.raw i).insert (hi.toLp _)) x =
              ∫ y in tsupport ρ.val, R h (x,y) * u y

private theorem kernel_row {S : Set (E d)} (hs : MeasurableSet S)
    (he : MemLp (S.indicator (fun _ => (1:ℝ))) 2 volume)
    (R : E d → ℂ) (hm : Measurable R) {D : ℝ} (hb : ∀ y ∈ S, ‖R y‖ ≤ D)
    (u : Amp d) :
    ‖∫ y in S, R y * u y‖ ≤ D * ‖he.toLp _‖ * ‖(u.toLp 2 : PhysicalSpace d)‖ := by
  let b := S.indicator (fun y => conj (R y))
  have hd : ∀ᵐ y ∂volume, ‖b y‖ ≤ D * ‖(S.indicator (fun _ => (1:ℝ))) y‖ := by
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ S
    · simpa [b,hy] using hb y hy
    simp [b,hy]
  have hmb : MemLp b 2 volume := he.of_le_mul
    (((Complex.continuous_conj.measurable.comp hm).indicator hs).aestronglyMeasurable) hd
  have hn : ‖hmb.toLp _‖ ≤ D * ‖he.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hmb.coeFn_toLp,he.coeFn_toLp,hd] with y hx hy hz
    rw [hx,hy]
    exact hz
  have hh : (∫ y in S, R y * u y) = inner ℂ (hmb.toLp _) (u.toLp 2 : PhysicalSpace d) := by
    rw [L2.inner_def,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hmb.coeFn_toLp,u.coeFn_toLp (p := 2) (by norm_num)] with y hx hy
    rw [hx,hy]
    by_cases h : y ∈ S <;> simp [b,h,mul_comm]
  rw [hh]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

omit [TopologicalSpace M] [ChartedSpace (E d) M] [BorelSpace M] in
/-- The constant depends only on the physical measure and the compact input set.
No differentiability or norm estimate for the integral operator is assumed. -/
theorem kernel_L2 [IsFiniteMeasure m] {S : Set (E d)} (hs : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : M × E d → ℂ) (D : ℝ), Measurable R →
      (∀ x : M, ∀ y ∈ S, ‖R (x,y)‖ ≤ D) →
      ∀ (u : Amp d) (v : Lp ℂ 2 m), (∀ᵐ x ∂m, v x = ∫ y in S, R (x,y) * u y) →
        ‖v‖ ≤ B * D * ‖(u.toLp 2 : PhysicalSpace d)‖ := by
  have he : MemLp (S.indicator (fun _ => (1:ℝ))) 2 volume :=
    memLp_indicator_const _ hs.measurableSet.nullMeasurableSet 1 (.inr hs.measure_lt_top.ne)
  have hc : MemLp (fun _ : M => (1:ℝ)) 2 m := memLp_const _
  refine ⟨‖he.toLp _‖ * ‖hc.toLp _‖,by positivity,fun R D hm hb u v hv => ?_⟩
  have ht : ‖v‖ ≤ (D * ‖he.toLp _‖ * ‖(u.toLp 2 : PhysicalSpace d)‖) * ‖hc.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv,hc.coeFn_toLp] with x hx h1
    rw [hx,h1,norm_one,mul_one]
    exact kernel_row hs.measurableSet he (fun y => R (x,y))
      (hm.comp (measurable_const.prodMk measurable_id)) (hb x) u
  exact ht.trans_eq (by ring)

theorem KernelTest.chart [IsFiniteMeasure m] (h : KernelTest P i q a) :
    ChartTest P i q a := by
  intro ρ χ hc hρ
  obtain ⟨R,hr,he⟩ := h ρ χ hc hρ
  obtain ⟨D,hD,hd⟩ := hr (accuracy d)
  obtain ⟨B,hB,hb⟩ := kernel_L2 (m := m) (S := tsupport ρ.val) ρ.compact
  refine ⟨B * D,mul_nonneg hB hD,?_⟩
  filter_upwards [hd,he] with t ht ht'
  intro u hu
  obtain ⟨hi,v,hv,heq⟩ := ht'.2 u hu
  refine ⟨hi,v,hv,?_⟩
  rw [mul_assoc B D]
  exact hb (R t) _ ht'.1 ht u _ heq

/-- Scalar quantization specified by classical left symbols and kernels. -/
structure KernelQuantization (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  order : accuracy d ≤ N+1
  chart : ∀ i : I, ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
    PhysicalClass (P.chart i).e.target a r ∧ C.ChartTaylor f i a ∧ KernelTest P i q a

theorem KernelQuantization.tested [IsFiniteMeasure m] (hq : C.KernelQuantization f q) :
    C.TestedQuantization f q := by
  refine ⟨hq.self,hq.order,fun i => ?_⟩
  obtain ⟨a,r,ha,he,ht⟩ := hq.chart i
  exact ⟨a,r,ha,he,ht.chart⟩

theorem KernelQuantization.joint [IsFiniteMeasure m] (hq : C.KernelQuantization f q) :
    C.JointQuantization f q := hq.tested.joint

end Coefficients
end BerryTabor.Canonical.Unity
