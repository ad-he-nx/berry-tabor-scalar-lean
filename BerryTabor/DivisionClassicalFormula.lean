module

public import BerryTabor.DivisionSymbolTail

@[expose] public section


/-!
# A finite expansion of the ordinary left symbol is sufficient

The full h-dependent symbol a on each spatial patch is only required
to agree with the smooth part σ up to O(h^(N+d)) in a polynomial
growth bound. The off-chart operator is controlled in L² norm.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

variable {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {N : ℕ}
    {H : X → ℝ}

open Tail

def LocalEquation (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (ρ : Cut (E d)) (h : ℝ) (a : E d × E d → ℂ)
    (R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m) : Prop :=
  ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport ρ.val →
    ∃ hi : MemLp (Tail.action a h u) 2 volume,
      (U.insert (u.toLp 2), U.insert (hi.toLp _) + R (u.toLp 2)) ∈ (P h).graph

structure ClassicalFormula (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (H : X → ℝ) (ρ : Cut (E d)) (N : ℕ) (σ : Spatial d) : Prop where
  growth : HasTemperateGrowth σ.val
  principal : ∀ w : E d × E d, w.1 ∈ tsupport ρ.val →
    σ.val (0,w) = (H (U.physical w) : ℂ)
  equation : ∃ (K : Set (E d)) (k : ℕ) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (a : E d × E d → ℂ) (R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m),
        Estimate (a - slice σ h) K k (C*h^(N+d)) ∧ ‖R‖ ≤ C*h^(N+d) ∧
        LocalEquation U P ρ h a R

theorem ClassicalFormula.leftFormula (L : ClassicalFormula U P H ρ N σ) :
    LeftFormula U P H ρ N σ where
  growth := L.growth
  principal := L.principal
  equation := by
    obtain ⟨K,k,C,hK,hC,he⟩ := L.equation
    obtain ⟨χ,-,hχ⟩ := cut_exists hK isOpen_univ (subset_univ _)
    have hχ' : ∀ x ∈ K, χ.val x = 1 := fun x hx => (hχ x hx).self_of_nhds
    let B : ℝ := ‖U.insert‖ * ‖χ.schwartz.toLp 2 volume‖
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨k,C * (B+1),by positivity,?_⟩
    filter_upwards [he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h hh (hp : 0 < h) (hl : h < 1)
    have hh' : ‖h‖ ≤ 1 := by rw [Real.norm_of_nonneg hp.le]; exact hl.le
    have hD : 0 ≤ C * h^(N+d) := by positivity
    obtain ⟨a,R,ha,hR,hg⟩ := hh
    have hv : Continuous (fun u : Amp d => (u.toLp 2 : PhysicalSpace d)) :=
      SchwartzMap.continuous_toLp
    have hr : Continuous (fun u : Amp d => R (u.toLp 2)) := by
      exact Continuous.comp (g := R) (f := fun u : Amp d => u.toLp 2 volume) R.continuous hv
    have hu : Continuous (fun u : Amp d => U.insert (ha.vector hh' hK u)) :=
      U.insert.continuous.comp (ha.vector_continuous hh' hK hD)
    refine ⟨fun u => U.insert (ha.vector hh' hK u) + R (u.toLp 2),
      hu.add hr,fun u hu => ?_⟩
    obtain ⟨hi,hi'⟩ := hg u hu
    refine ⟨?_,Tail.acts_split L.growth ha hh' hK u _ hi hi'⟩
    refine (norm_add_le _ _).trans ((add_le_add
      (U.insert.le_of_opNorm_le_of_le le_rfl (ha.vector_bound hh' hK hD u hχ'))
      (R.le_of_opNorm_le hR _)).trans ?_)
    have hm := moment_nonneg k h u
    unfold B at hB ⊢
    nlinarith only [mul_nonneg hD hm,
      mul_nonneg (mul_nonneg hD hB) (norm_nonneg (u.toLp 2 volume))]

def ClassicalFormula.complete (L : ClassicalFormula U P H ρ N σ) : Complete U P H ρ N :=
  L.leftFormula.complete

end BerryTabor.Canonical.Transport.Plane
