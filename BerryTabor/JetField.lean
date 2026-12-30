module

public import BerryTabor.JetSubstitution
public import BerryTabor.MorseParameter

@[expose] public section


/-! # Smooth physical jets and their parameter dependence -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k : ℕ} {f g : E → F} {x : E}

namespace Field
abbrev Data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  ∀ i : Fin (k+1), E [×i.val]→L[ℝ] ℝ

def field (k : ℕ) (u : E → ℝ) (x : E) : Data E k :=
  fun i => iteratedFDeriv ℝ i.val u x

theorem finite [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Data E k) := by
  have he (j : ℕ) : FiniteDimensional ℝ (E [×j]→L[ℝ] ℝ) := by
    induction j with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearEquiv.finiteDimensional
    | succ j ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E)
        ℝ).symm.toLinearEquiv.finiteDimensional
  have : ∀ i : Fin (k+1), FiniteDimensional ℝ (E [×i.val]→L[ℝ] ℝ) := fun i => he i.val
  unfold Data
  infer_instance

theorem smooth_iterated {u : F × E → G} (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    ContDiff ℝ ∞ (fun w : F × E => iteratedFDeriv ℝ k (Morse.slice u w.1) w.2) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.contDiff.comp hu
  | succ k ih =>
    let g (w : F × E) := iteratedFDeriv ℝ k (Morse.slice u w.1) w.2
    have hg : ContDiff ℝ ∞ g := ih
    have h : (fun w : F × E => fderiv ℝ (iteratedFDeriv ℝ k (Morse.slice u w.1)) w.2) =
        fun w => (fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ F E) :=
      funext fun w => Morse.partial_deriv hg w.1 w.2
    have hs : ContDiff ℝ ∞ (fun w : F × E =>
        fderiv ℝ (iteratedFDeriv ℝ k (Morse.slice u w.1)) w.2) := by
      rw [h]
      exact (hg.fderiv_right (by simp)).clm_comp contDiff_const
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E)
      G).symm.toContinuousLinearEquiv.contDiff.comp hs

theorem smooth {u : E → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (field k u) :=
  contDiff_pi.mpr fun _ => hu.iteratedFDeriv_right (by simp)

theorem family {u : F × E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun w : F × E => field k (Morse.slice u w.1) w.2) :=
  contDiff_pi.mpr fun i => smooth_iterated hu i.val

variable {u v : E → ℝ}

theorem eventual (h : u =ᶠ[𝓝 x] v) : field k u =ᶠ[𝓝 x] field k v := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact funext fun i => (hz.iteratedFDeriv (𝕜 := ℝ) i.val).eq_of_nhds

theorem flat (h : Flat (n+k) (u-v) x) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Flat n (field k u - field k v) x := by
  have he : field k u - field k v = field k (u-v) := by
    funext y i
    change _ = iteratedFDeriv ℝ i.val (u-v) y
    rw [iteratedFDeriv_sub (hu.of_le (by simp)) (hv.of_le (by simp))]
    rfl
  rw [he]
  intro j hj
  apply ContinuousMultilinearMap.ext
  intro m
  funext i
  let L : Data E k →L[ℝ] (E [×i.val]→L[ℝ] ℝ) := ContinuousLinearMap.proj i
  have ht := (h.mono (m := n+i.val) (by omega)).iterated (hu.sub hv) j hj
  change iteratedFDeriv ℝ j (L ∘ field k (u-v)) x = 0 at ht
  rw [L.iteratedFDeriv_comp_left (smooth (u := u-v) (k := k) (hu.sub hv)).contDiffAt (by simp)] at ht
  exact congrArg (fun c : E [×j]→L[ℝ] (E [×i.val]→L[ℝ] ℝ) => c m) ht

end Field
end BerryTabor.Canonical.Division
