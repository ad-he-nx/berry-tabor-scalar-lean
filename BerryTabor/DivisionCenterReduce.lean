module

public import BerryTabor.DivisionCenterTerms

@[expose] public section


/-! # Exact first reduction including all the passive action offsets -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory Critical Stationary
open Nonstationary (Variables osc wave)
open scoped ContDiff

variable {d n m : ℕ} {S : E d × E d → ℝ} {a b : Domain d → ℂ}
    {t : ℝ} {x : E d} {c g : Fin d → Domain d → ℂ}

theorem split_passive (hφ : ContDiff ℝ ∞ (exponent S t))
    (ha : Smooth univ a) (hg : ∀ i, Smooth univ (g i))
    (he : ∀ p : Domain d, a p = b p + ∑ i, (action p.2 - x) i • g i p)
    (h : ℝ) (u : E (d+d)) :
    phaseIntegral (exponent S t) a h u =
      phaseIntegral (exponent S t) b h u +
        ∑ i, ((Bilinear.split d u).2 - x) i • phaseIntegral (exponent S t) (g i) h u := by
  let ψ := fun y => exponent S t (u,y)
  let v := (Bilinear.split d u).2 - x
  let F (f : Domain d → ℂ) (y : E d) := slice f h u y * wave ψ h y
  have hs : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hi {f : Domain d → ℂ} (hf : Smooth univ f) : Integrable (F f) :=
    Nonstationary.integrable hs (hf.slice_smooth h u) (hf.slice_compact h u) h
  have hx : F b = fun y => F a y - ∑ i, v i • F (g i) y := by
    funext y
    simp only [F,slice]
    rw [he (h,u,y),add_mul,Finset.sum_mul]
    simp only [action,rearrange,smul_mul_assoc,v,add_sub_cancel_right]
  change (∫ y, F a y) = (∫ y, F b y) + ∑ i, v i • ∫ y, F (g i) y
  have hz (i) : Integrable (fun y => v i • F (g i) y) := (hi (hg i)).smul (v i)
  rw [hx,integral_sub (hi ha) (integrable_finsetSum _ (fun i _ => hz i)),
    integral_finsetSum _ (fun i _ => hz i)]
  simp_rw [integral_smul]
  rw [sub_add_cancel]

theorem reduce_center (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hk : HasCompactSupport a) (hf : FlatCore S t x (m+2) a) :
    ∃ (b : Domain d → ℂ) (g : Fin d → Domain d → ℂ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ FlatCore S t x m b ∧
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ FlatCore S t x m (g i)) ∧
      ∀ h : ℝ, 0 < h → ∀ u : E (d+d),
        phaseIntegral (exponent S t) a h u =
        h * phaseIntegral (exponent S t) b h u +
        ∑ i, ((Bilinear.split d u).2 - x) i • phaseIntegral (exponent S t) (g i) h u := by
  obtain ⟨β,hβ,hc,_,h₁⟩ := smooth_mask hk (U := univ) (fun _ _ => univ_mem)
  let f := term S t x a β
  let b := f (basisTime d)
  let g (i) := f (basisGrad i)
  let l (p : Domain d) := p.1 • b p + ∑ i, gradient (exponent S t) p.2 i • g i p
  have hb (p) : β p • a p = a p := by
    by_cases h : p ∈ tsupport a
    · rw [show β p = 1 from (h₁ p h).eq_of_nhds,one_smul]
    rw [image_eq_zero_of_notMem_tsupport h,smul_zero]
  have h₀ (v) : ContDiff ℝ ∞ (f v) := term_smooth hs t x ha hβ v
  have hm (v) : FlatCore S t x (m+1) (f v) := term_flat hs ht ha hf (by omega) hβ v
  have h₀' (v) (p : Domain d) (hp : p ∉ tsupport β) : f v p = 0 := by
    unfold f
    rw [term,image_eq_zero_of_notMem_tsupport hp,zero_smul]
  have hc' (v) : Smooth univ (f v) := smooth_on_univ (h₀ v) hc (h₀' v)
  have hl := lowered_support (isClosed_tsupport β) (h₀' (basisTime d)) (fun i => h₀' (basisGrad i))
  refine ⟨lowered b g,fun i => f (basisAction i),lowered_smooth (h₀ _) (fun i => h₀ _),
    hc.of_isClosed_subset (isClosed_tsupport _) hl,
    lower_flat (h₀ _) (fun i => h₀ _) (hm _) (fun i => hm _),?_,?_⟩
  · intro i
    exact ⟨h₀ _,HasCompactSupport.intro hc (h₀' _),
      fun u hu hi => (hm _ u hu hi).mono (Nat.le_succ m)⟩
  intro h hh u
  have hφ := exponent_smooth hs t
  have ha' := smooth_on_univ ha hk (fun _ hp => image_eq_zero_of_notMem_tsupport hp)
  rw [split_passive (b := l) (g := fun i => f (basisAction i)) hφ ha' (fun i => hc' _)
    (centered_resolution hs ht ha hf (by omega) hb)]
  rw [gain_of_resolution (b := b) (c := g) hφ (hc' _) (fun _ => hc' _)
    (a := l) (fun _ => rfl) h hh]

end BerryTabor.Canonical.Division
