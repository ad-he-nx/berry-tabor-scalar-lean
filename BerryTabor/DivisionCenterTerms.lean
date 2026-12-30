module

public import BerryTabor.DivisionCenter
public import BerryTabor.DivisionLower

@[expose] public section


/-! # The finite resolution and its vanishing orders -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory Critical Stationary
open scoped ContDiff

variable {d n m : ℕ} {S : E d × E d → ℝ} {a b : Domain d → ℂ}
    {t : ℝ} {x : E d} {β : Domain d → ℝ} {c : Fin d → Domain d → ℂ}

def basisTime (d : ℕ) : Coordinates d := (1,0,0)
def basisGrad (i : Fin d) : Coordinates d := (0,Pi.single i 1,0)
def basisAction (i : Fin d) : Coordinates d := (0,0,Pi.single i 1)

theorem split_coord (v : Coordinates d) :
    v = v.1 • basisTime d + (∑ i, v.2.1 i • basisGrad i) + ∑ i, v.2.2 i • basisAction i := by
  ext i <;> simp [basisTime,basisGrad,basisAction,Prod.fst_sum,Prod.snd_sum,
    Finset.sum_apply,Pi.single_apply]

def term (S : E d × E d → ℝ) (t : ℝ) (x : E d) (a : Domain d → ℂ)
    (β : Domain d → ℝ) (v : Coordinates d) (p : Domain d) :=
  β p • coefficients S t x a p v

theorem term_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (x : E d) (ha : ContDiff ℝ ∞ a)
    (hβ : ContDiff ℝ ∞ β) (v : Coordinates d) :
    ContDiff ℝ ∞ (term S t x a β v) :=
  hβ.smul ((coefficients_smooth hs t x ha).clm_apply contDiff_const)

theorem term_flat (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hf : FlatCore S t x n a) (hm : m < n) (hβ : ContDiff ℝ ∞ β) (v : Coordinates d) :
    FlatCore S t x m (term S t x a β v) := by
  intro u hg hu
  have hc := coefficients_smooth hs t x ha
  have hv := (coefficients_flat hs ht ha hf hm hg hu).post hc
    (ContinuousLinearMap.apply ℝ ℂ v)
  exact hv.smul ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp hc) hβ

theorem centered_resolution (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hf : FlatCore S t x n a) (hn : 0 < n) (hβ : ∀ p, β p • a p = a p) (p : Domain d) :
    a p = p.1 • term S t x a β (basisTime d) p +
      (∑ i, gradient (exponent S t) p.2 i • term S t x a β (basisGrad i) p) +
      ∑ i, (action p.2 - x) i • term S t x a β (basisAction i) p := by
  let L : Coordinates d →L[ℝ] ℂ := β p • coefficients S t x a p
  have he : L (coordAt S t x p) = a p := by
    unfold L
    rw [smul_apply,coefficients_eq hs ht ha hf hn,hβ]
  rw [← he,split_coord (coordAt S t x p),map_add,map_add,map_smul,map_sum,map_sum]
  simp only [map_smul]
  rfl

theorem lower_flat (hb : ContDiff ℝ ∞ b) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hf : FlatCore S t x (m+1) b) (hg : ∀ i, FlatCore S t x (m+1) (c i)) :
    FlatCore S t x m (lowered b c) := by
  intro u hu hi
  have ht (i) : ContDiff ℝ ∞ (transverse i (c i)) :=
    ((hc i).fderiv_right (by simp)).clm_apply contDiff_const
  have hv (i) : Flat m (transverse i (c i)) (0,u) :=
    ((hg i u hu hi).deriv (Nat.lt_succ_self _)).post ((hc i).fderiv_right (by simp))
      (ContinuousLinearMap.apply ℝ ℂ (0,0,Critical.axis i))
  have hs : ContDiff ℝ ∞ (∑ i, transverse i (c i)) := by
    rw [show (∑ i, transverse i (c i)) = fun y => ∑ i, transverse i (c i) y from
      funext (fun y => Finset.sum_apply y _ _)]
    exact ContDiff.sum fun _ _ => ht _
  let M : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ) Complex.I
  have hz := ((hf u hu hi).mono (Nat.le_succ m)).add
    ((Flat.sum Finset.univ ht hv).post hs M) hb (M.contDiff.comp hs)
  simpa only [lowered,M,Function.comp_def,Pi.add_def,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,Finset.sum_apply] using! hz

end BerryTabor.Canonical.Division
