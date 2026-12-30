module

public import BerryTabor.ChangeDensityMask

@[expose] public section


/-!
# Realizing a prescribed principal coefficient by an actual mixed integral

One compactly supported smooth cutoff works for every smooth function
supported sufficiently close to the common source. Both shears and the
nonlinear configuration change are retained. The actual Term.result
has exactly the prescribed trace on the entire action diagonal.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Overlap
open Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ} (U : Overlap d)

theorem realize_principal :
    ∃ V ∈ 𝓝 U.a, ∃ χ : Data d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U.safeSet ∧ χ =ᶠ[𝓝 U.base] 1 ∧
      ∀ g : E d × E d → ℂ, ContDiff ℝ ∞ g → tsupport g ⊆ V →
      ∃ T : Term d, T.U = U ∧ T.A = U.amplitude χ g ∧
        HasCompactSupport T.A ∧ (∀ x, T.result.b (diagPoint x) = g x) ∧
        ∀ h : ℝ, 0 < h → ∀ I J, U.contribution (U.amplitude χ g) h I J =
          T.result.evaluate h I J := by
  obtain ⟨X,hX,m,hm,hformula⟩ := U.principal
  obtain ⟨χ,hχ,hc,hi,h1⟩ := Critical.smooth_mask (isCompact_singleton (x := U.base))
    (U := U.safeSet) (by intro x hx; rw [mem_singleton_iff.mp hx]; exact U.safe_near)
  have he : χ =ᶠ[𝓝 U.base] 1 := h1 _ rfl
  let V := X ∩ {x | χ (U.diagonalInput x) = 1}
  have hv : V ∈ 𝓝 U.a := inter_mem hX (U.data_tendsto.eventually he)
  refine ⟨V,hv,χ,hχ,hc,hi,he,fun g hg hs => ?_⟩
  let A := U.amplitude χ g
  have ha := U.amplitude_smooth hχ hi hg
  have hin := U.amplitude_support hi g
  let T := U.localized ha hin
  have hcomp : HasCompactSupport A := hc.smul_right
  refine ⟨T,rfl,rfl,hcomp,?_,fun h hh I J => T.eval h hh I J⟩
  obtain ⟨hu,hz⟩ := hformula A ha hin
  intro x
  by_cases hx : x ∈ X
  · have hh : T.result.b (diagPoint x) =
        (U.phaseCorrection:ℂ) * (m x • U.amplitude χ g (U.diagonalInput x)) := hu x hx
    rw [hh,U.scale_cancels (hm x hx).1 (hm x hx).2 hi g]
    by_cases h : x ∈ tsupport g
    · have hχx : χ (U.diagonalInput x) = 1 := (hs h).2
      rw [hχx,one_smul]
    rw [image_eq_zero_of_notMem_tsupport h,smul_zero]
  have h : x ∉ tsupport g := fun hu => hx (hs hu).1
  rw [image_eq_zero_of_notMem_tsupport h]
  exact hz x hx

end BerryTabor.Canonical.Transport.Overlap
