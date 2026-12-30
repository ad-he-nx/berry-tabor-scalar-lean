module

public import BerryTabor.DivisionJet

@[expose] public section


/-! # Vanishing jets and smooth nonlinear substitutions -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k : ℕ} {f g : E → F} {x : E}

namespace Flat

theorem congr (hf : Flat n f x) (h : g =ᶠ[𝓝 x] f) : Flat n g x := by
  intro i hi
  rw [(h.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds,hf i hi]

theorem clm {B : E → F →L[ℝ] G} (hf : Flat n f x) (hs : ContDiff ℝ ∞ f)
    (hb : ContDiff ℝ ∞ B) : Flat n (fun z => B z (f z)) x := by
  intro i hi
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDeriv_clm_apply hb hs x (by simp : (i:ℕ∞ω) ≤ ∞)).trans_eq ?_
  exact Finset.sum_eq_zero fun j _ => by rw [hf (i-j) (by omega),norm_zero,mul_zero]

theorem iterated (hf : Flat (n+k) f x) (hs : ContDiff ℝ ∞ f) :
    Flat n (iteratedFDeriv ℝ k f) x := by
  induction k generalizing n with
  | zero =>
    exact hf.post hs (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ k ih =>
    have h : Flat (n+1) (iteratedFDeriv ℝ k f) x := ih (hf.mono (by omega))
    have hd := h.deriv (Nat.lt_succ_self _)
    rw [iteratedFDeriv_succ_eq_comp_left]
    have hu : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) := hs.iteratedFDeriv_right (by simp)
    exact hd.post (hu.fderiv_right (by simp))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem substitute [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]
    (hd : Flat n (f-g) x) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B : E × F → G} (hb : ContDiff ℝ ∞ B) :
    Flat n (fun y => B (y,f y) - B (y,g y)) x := by
  let C (z : E × F) := B (z.1,g z.1 + z.2)
  have hc : ContDiff ℝ ∞ C :=
    hb.comp (contDiff_fst.prodMk ((hg.comp contDiff_fst).add contDiff_snd))
  have hs := (Hadamard.quotient_smooth hc).comp (contDiff_id.prodMk (hf.sub hg))
  apply (hd.clm (hf.sub hg) hs).congr
  exact Eventually.of_forall fun y => by
    change _ = Hadamard.quotient C (y,f y - g y) (f y - g y)
    simp only [Hadamard.quotient_eq hc,C,add_sub_cancel,add_zero]

end Flat
end BerryTabor.Canonical.Division
