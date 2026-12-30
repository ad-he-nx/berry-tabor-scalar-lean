module

public import BerryTabor.DivisionSupport

@[expose] public section


/-!
# Exact division of a compact amplitude

Use the resolution at fixed projected coordinates to arrange compact
support of both coefficients before integrating by parts.
-/
noncomputable section
namespace BerryTabor.Canonical.Division
open MeasureTheory Filter Set Topology Critical
open Nonstationary (Variables directional wave osc)
open scoped ContDiff

section

variable {m n : ℕ} {a b : Param n m → ℂ} {c : Fin m → Param n m → ℂ}
    {φ : Base n m → ℝ} {K : Set (Param n m)}

def lowered (b : Param n m → ℂ) (c : Fin m → Param n m → ℂ) (p : Param n m) :=
  b p + Complex.I * ∑ i, transverse i (c i) p

theorem lowered_smooth (hb : ContDiff ℝ ∞ b) (hc : ∀ i, ContDiff ℝ ∞ (c i)) :
    ContDiff ℝ ∞ (lowered b c) :=
  hb.add (contDiff_const.mul (ContDiff.sum fun i _ =>
    ((hc i).fderiv_right (by simp)).clm_apply contDiff_const))

theorem lowered_support (hk : IsClosed K)
    (hb : ∀ p ∉ K, b p = 0) (hc : ∀ i, ∀ p ∉ K, c i p = 0) :
    tsupport (lowered b c) ⊆ K := by
  apply closure_minimal _ hk
  intro p hp
  by_contra hn
  have he (i) : transverse i (c i) p = 0 := by
    have hh : c i =ᶠ[𝓝 p] 0 := by
      filter_upwards [hk.isOpen_compl.mem_nhds hn] with x hx
      exact hc i x hx
    rw [transverse,hh.fderiv_eq]
    simp
  exact hp (by simp [lowered,hb p hn,he])

theorem smooth_on_univ (ha : ContDiff ℝ ∞ a) (hk : IsCompact K)
    (h : ∀ p ∉ K, a p = 0) : Smooth univ a :=
  ⟨ha,Prod.snd '' K,subset_univ _,hk.image continuous_snd,
    fun p hp => h p (fun hn => hp ⟨p,hn,rfl⟩)⟩

theorem gain_of_resolution (hφ : ContDiff ℝ ∞ φ) (hb : Smooth univ b)
    (hc : ∀ i, Smooth univ (c i))
    (he : ∀ p, a p = p.1 • b p + ∑ i, gradient φ p.2 i • c i p)
    (h : ℝ) (hh : 0 < h) (x : Variables n) :
    phaseIntegral φ a h x = h * phaseIntegral φ (lowered b c) h x := by
  let ψ := fun y => φ (x,y)
  let f := slice b h x
  let u (i : Fin m) := slice (c i) h x
  let g (i : Fin m) (y : Variables m) := (fderiv ℝ ψ y (axis i)) • u i y
  let r (i : Fin m) := directional (u i) (axis i)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ ∞ f := hb.slice_smooth h x
  have hf' : HasCompactSupport f := hb.slice_compact h x
  have hu (i) : ContDiff ℝ ∞ (u i) := (hc i).slice_smooth h x
  have hu' (i) : HasCompactSupport (u i) := (hc i).slice_compact h x
  have hg (i) : ContDiff ℝ ∞ (g i) :=
    ((hψ.fderiv_right (by simp)).clm_apply contDiff_const).smul (hu i)
  have hg' (i) : HasCompactSupport (g i) :=
    HasCompactSupport.of_support_subset_isCompact (hu' i)
      (fun y hy => by_contra (fun hn => hy (by
        change _ • u i y = _
        rw [image_eq_zero_of_notMem_tsupport hn,smul_zero])))
  have hr (i) : ContDiff ℝ ∞ (r i) := Nonstationary.directional_smooth (hu i) _
  have hr' (i) : HasCompactSupport (r i) := Nonstationary.directional_compact (hu' i) _
  have ha : slice a h x = fun y => (h:ℂ) * f y + 1 * ∑ i, g i y := by
    funext y
    rw [one_mul]
    change a (h,x,y) = _
    rw [he]
    simp only [ψ,g,gradient_slice hφ,Complex.real_smul]
    rfl
  have hl : slice (lowered b c) h x = fun y => (1:ℂ) * f y + Complex.I * ∑ i, r i y := by
    funext y
    rw [one_mul]
    refine congrArg (_ + ·) ?_
    apply congrArg (Complex.I * ·)
    exact Finset.sum_congr rfl fun i _ => congrFun ((hc i).slice_derivative h x i) y
  have step (i) : osc volume ψ (g i) h = Complex.I * h * osc volume ψ (r i) h :=
    Nonstationary.one_step volume hψ (hu i) (hu' i) hh _
  rw [phaseIntegral,phaseIntegral,ha,hl,osc_combination h hψ _ _ hf hf' hg hg',
    osc_combination h hψ _ _ hf hf' hr hr']
  simp_rw [step]
  rw [← Finset.mul_sum]
  ring

end
end BerryTabor.Canonical.Division
