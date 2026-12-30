module

public import BerryTabor.TestSpacePair
public import BerryTabor.PlaneRule

@[expose] public section


/-! # Superposition depends continuously and linearly on the compact symbols -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Test
open Stationary MeasureTheory Set Topology Filter ContDiffMapSupportedIn
open scoped FourierTransform Distributions ContDiff BoundedContinuousFunction
variable {d n : ℕ} {S : TopologicalSpace.Compacts (Left.Data d)} {h : ℝ}

abbrev Symbols (n : ℕ) (S : TopologicalSpace.Compacts (Left.Data d)) :=
  𝓓_{S}(Left.Data d,Fin n → ℂ)

variable (hh : 0 < h) (i : Fin n) (b : Symbols n S)

def part (i : Fin n) (b : Symbols n S) (z : Left.Data d) : ℂ := b z i

theorem smooth_part : ContDiff ℝ ∞ (part i b) := (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℝ] ℂ).contDiff.comp b.contDiff

theorem compact_part : HasCompactSupport (part i b) := by
  apply HasCompactSupport.of_support_subset_isCompact S.isCompact
  intro z hz
  by_contra hn
  exact hz (congrFun (b.zero_on_compl hn) i)

def leaf (s : E d) := Plane.vector (smooth_part i b) (compact_part i b) hh s

theorem leaf_ae (s : E d) :
    ⇑(leaf hh i b s) =ᵐ[volume] fun x => Plane.profile (part i b) h (s,x) :=
  Plane.vector_ae _ _ _ _

theorem leaf_bound (S : TopologicalSpace.Compacts (Left.Data d)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Symbols n S) (s : E d),
      ‖leaf hh i b s‖ ≤ ‖toBoundedContinuousFunctionCLM ℝ b‖ * B := by
  let W := (fun z : Left.Data d => z.2.1) '' (S : Set (Left.Data d))
  have hk : IsCompact W := S.isCompact.image continuous_snd.fst
  have he : MemLp (W.indicator (fun _ => (1:ℝ))) 2 volume :=
    memLp_indicator_const _ hk.measurableSet.nullMeasurableSet 1 (.inr hk.measure_lt_top.ne)
  refine ⟨‖he.toLp _‖,norm_nonneg _,fun b s => ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [leaf_ae hh i b s,he.coeFn_toLp] with x hx hy
  rw [hx,hy,Plane.profile,norm_mul,norm_osc,mul_one]
  by_cases hw : x ∈ W
  · rw [indicator_of_mem hw,norm_one,mul_one]
    exact (norm_le_pi_norm (b _) i).trans
      ((toBoundedContinuousFunctionCLM ℝ b).norm_coe_le_norm _)
  have hz : (h,x,h • s) ∉ (S : Set (Left.Data d)) := fun e => hw ⟨_,e,rfl⟩
  simp [part,b.zero_on_compl hz,hw]

def applyTest (u : Amp d) := ∫ s, Plane.term (smooth_part i b) (compact_part i b) hh u s

theorem apply_eq (u : Amp d) {v : E d → ℂ} (hv : MemLp v 2 volume)
    (he : ∀ x, Left.action (part i b) h x u = v x) :
    applyTest hh i b u = hv.toLp v :=
  Plane.synthesis _ _ _ u hv he

theorem estimate (S : TopologicalSpace.Compacts (Left.Data d)) (u : Amp d) :
    ∃ C : ℝ, ∀ b : Symbols n S, ‖applyTest hh i b u‖ ≤ ‖toBoundedContinuousFunctionCLM ℝ b‖ * C := by
  obtain ⟨B,hB,hb⟩ := leaf_bound hh i S
  refine ⟨B * ∫ s, ‖(𝓕 u) s‖,fun b => ?_⟩
  rw [← mul_assoc,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (Plane.integrable_term _ _ _ _).norm
    ((𝓕 u).integrable.norm.const_mul _) (fun s => ?_)
  rw [Plane.term,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb b s) (norm_nonneg _)

end BerryTabor.Canonical.Transport.Test
