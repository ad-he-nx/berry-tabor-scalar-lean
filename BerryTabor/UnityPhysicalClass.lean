module

public import BerryTabor.UnityClassicalQuantization
public import BerryTabor.UnityGrowth

@[expose] public section


/-!
# One smooth uncut left symbol on each chart

The estimates are local on the open spatial domain. Bounds on values or
derivatives of the raw symbol outside that domain are irrelevant.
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

variable {U K : Set (E d)} {χ : Plane.Cut (E d)}


def positions (U : Set (E d)) := {z : Left.Data d | z.2.1 ∈ U}

def outputSymbol (χ : Plane.Cut (E d)) (a : ℝ → PhasePoint d → ℂ)
    (h : ℝ) (w : PhasePoint d) := (χ.val w.1 : ℂ) * a h w

structure PhysicalClass (U : Set (E d)) (a : ℝ → PhasePoint d → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  smooth : ContDiffOn ℝ ∞ (uncurry a) (positions U)
  elliptic : ∀ K : Set (E d), IsCompact K → K ⊆ U →
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ∀ x ∈ K, ∀ ξ, symbolWeight r (coord d ξ) ≤ C * ((a 0 (x,ξ)).re + c)
  estimates : ∀ K : Set (E d), IsCompact K → K ⊆ U →
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 δ, ∀ x ∈ K, ∀ ξ,
      ‖iteratedFDeriv ℝ n (uncurry a) (h,x,ξ)‖ ≤ C * symbolWeight r (coord d ξ) ∧
      ‖(fderiv ℝ (iteratedFDeriv ℝ n (uncurry a)) (h,x,ξ)).comp (momentumInclusion d)‖ ≤
        C * symbolWeight (r-1) (coord d ξ)

namespace PhysicalClass

theorem opened (ho : IsOpen U) : IsOpen (positions U) :=
  ho.preimage continuous_snd.fst

def factor (χ : Plane.Cut (E d)) (z : Left.Data d) := (χ.val z.2.1 : ℂ)

theorem factor_smooth (χ : Plane.Cut (E d)) : ContDiff ℝ ∞ (factor χ) :=
  Complex.ofRealCLM.contDiff.comp (χ.smooth.comp contDiff_snd.fst)

theorem factor_bounds (χ : Plane.Cut (E d)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ n (factor χ) z‖ ≤ B := by
  let u := fun x => (χ.val x : ℂ)
  have hc : HasCompactSupport u := χ.compact.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp χ.smooth
  obtain ⟨B,hb⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (by simp))
  let L : Left.Data d →L[ℝ] E d :=
    (ContinuousLinearMap.fst ℝ (E d) (E d)).comp (ContinuousLinearMap.snd ℝ ℝ (PhasePoint d))
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => L)
  refine ⟨‖A‖*B,mul_nonneg (norm_nonneg A) ((norm_nonneg _).trans (hb 0)),fun z => ?_⟩
  change ‖iteratedFDeriv ℝ n (u ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hs _ (by simp)]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

theorem vanish (a : ℝ → PhasePoint d → ℂ) {z : Left.Data d}
    (hx : z.2.1 ∉ tsupport χ.val) : uncurry (outputSymbol χ a) =ᶠ[𝓝 z] 0 := by
  filter_upwards [continuous_snd.fst.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)]
    with w hw
  change (χ.val w.2.1 : ℂ) * a w.1 w.2 = 0
  rw [show χ.val w.2.1 = 0 from hw,Complex.ofReal_zero,zero_mul]

theorem smooth_output (ha : PhysicalClass U a r) (ho : IsOpen U)
    (hχ : tsupport χ.val ⊆ U) : ContDiff ℝ ∞ (uncurry (outputSymbol χ a)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hx : z.2.1 ∈ tsupport χ.val
  · exact (factor_smooth χ).contDiffAt.mul (ha.smooth.contDiffAt
      ((opened ho).mem_nhds (show z ∈ positions U from hχ hx)))
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (vanish a hx)

theorem product_bound (χ : Plane.Cut (E d)) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U' : Set (E d)) (z : Left.Data d) (u : Left.Data d → ℂ) (L : ℝ),
      IsOpen U' → z ∈ positions U' → ContDiffOn ℝ ∞ u (positions U') →
      (∀ j, ‖iteratedFDeriv ℝ j u z‖ ≤ C j * L) →
      ‖iteratedFDeriv ℝ n (fun t => factor χ t * u t) z‖ ≤ B * L := by
  choose D hD hd using factor_bounds χ
  let b := fun i => (n.choose i : ℝ) * D i * C (n-i)
  have hb (i) : 0 ≤ b i := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD _)) (hC _)
  refine ⟨∑ i ∈ Finset.range (n+1), b i,Finset.sum_nonneg fun _ _ => hb _,?_⟩
  intro U' z u L ho hz hu he
  have hw (j : ℕ) (g : Left.Data d → ℂ) :
      iteratedFDerivWithin ℝ j g (positions U') z = iteratedFDeriv ℝ j g z :=
    iteratedFDerivWithin_of_isOpen _ (opened ho) hz
  have ht := norm_iteratedFDerivWithin_mul_le (factor_smooth χ).contDiffOn hu
    (opened ho).uniqueDiffOn hz (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [hw] at ht
  rw [Finset.sum_mul]
  apply ht.trans
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hd i z) (Nat.cast_nonneg _))
    (he (n-i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hD i))).trans_eq
      (by unfold b; ring)

end PhysicalClass
end BerryTabor.Canonical.Unity
