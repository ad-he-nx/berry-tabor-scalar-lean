module

public import BerryTabor.DivisionLower

@[expose] public section


/-!
# Compact division in arbitrary open support collars

The original projection to (h, auxiliary variable, action) is retained
even when the prescribed window has no open extension at the boundary.
-/
noncomputable section
namespace BerryTabor.Canonical.Division
open Stationary MeasureTheory Filter Set Topology Critical
open scoped ContDiff

variable {d : ℕ} {S : E d × E d → ℝ} {t : ℝ} {a : Domain d → ℂ}
    {U : Set (Domain d)}

theorem compact_gain (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hz : ZeroOnCritical (exponent S t) a)
    (hu : ∀ p ∈ tsupport a, U ∈ 𝓝 p) :
    ∃ b : Domain d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ U ∩ row ⁻¹' (row '' tsupport a) ∧
      ∀ h : ℝ, 0 < h → ∀ x, phaseIntegral (exponent S t) a h x =
        h * phaseIntegral (exponent S t) b h x := by
  obtain ⟨β,hβ,hcβ,hU,h₁⟩ := smooth_mask hc hu
  let K := row '' tsupport a
  let L := tsupport β ∩ row ⁻¹' K
  have hk : IsClosed K := (hc.image row_cont).isClosed
  have hl : IsCompact L := hcβ.inter_right (hk.preimage row_cont)
  have he (p : Domain d) (hp : row p ∉ K) : a p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hv => hp ⟨p,hv,rfl⟩)
  let b := fun p => β p • timeCoeff S t a p
  let c := fun (i : Fin d) p => β p • spaceCoeff S t a p (Pi.single i 1)
  have hb : ContDiff ℝ ∞ b := hβ.smul (timeCoeff_smooth hs t ha)
  have hC (i) : ContDiff ℝ ∞ (c i) :=
    hβ.smul ((spaceCoeff_smooth hs t ha).clm_apply contDiff_const)
  have hb₀ (p) (hp : p ∉ L) : b p = 0 := by
    by_cases h : p ∈ tsupport β
    · simp [b,timeCoeff_zero hs ht ha hz hk he (show row p ∉ K from fun h' => hp ⟨h,h'⟩)]
    simp [b,image_eq_zero_of_notMem_tsupport h]
  have hc₀ (i p) (hp : p ∉ L) : c i p = 0 := by
    by_cases h : p ∈ tsupport β
    · simp [c,spaceCoeff_zero S t hk he (show row p ∉ K from fun h' => hp ⟨h,h'⟩)]
    simp [c,image_eq_zero_of_notMem_tsupport h]
  have hsub := lowered_support hl.isClosed hb₀ hc₀
  refine ⟨lowered b c,lowered_smooth hb hC,hl.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (fun _ hx => ⟨hU hx.1,hx.2⟩),?_⟩
  apply gain_of_resolution (exponent_smooth hs t) (smooth_on_univ hb hl hb₀)
    (fun i => smooth_on_univ (hC i) hl (hc₀ i))
  intro p
  have hv : a p = β p • a p := by
    by_cases h : p ∈ tsupport a
    · rw [show β p = 1 from (h₁ p h).eq_of_nhds,one_smul]
    rw [image_eq_zero_of_notMem_tsupport h,smul_zero]
  rw [hv,resolution hs ht ha hz p,smul_add,Finset.smul_sum]
  exact congrArg₂ (· + ·) (smul_comm _ _ _) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

end BerryTabor.Canonical.Division
