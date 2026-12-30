module

public import BerryTabor.RareCriticalAmplitude

@[expose] public section


/-!
# Local division for regular phase functions

Near a critical point, use the submersion theorem on the auxiliary
gradient. Elsewhere a single nonzero component of this gradient
suffices to perform exact integration by parts.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (Variables osc directional reciprocalAway)

variable {m n : ℕ} {a : Param n m → ℂ} {φ : Base n m → ℝ} {O : Set (Base n m)}

theorem smooth_mask {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S U : Set E} (hS : IsCompact S) (hU : ∀ x ∈ S, U ∈ 𝓝 x) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ S, χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨V,hV,hSV,hVU,hc⟩ := exists_open_between_and_isCompact_closure hS isOpen_interior
    (show S ⊆ interior U from fun x hx => mem_interior_iff_mem_nhds.mpr (hU x hx))
  obtain ⟨f,hf,hs,hr⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,ha,hl⟩ := hS.exists_forall_le' hs.continuous.continuousOn
    (a := 0) (fun x hx => lt_of_le_of_ne (hr (mem_range_self x)).1
      (Ne.symm (show f x ≠ 0 from (hf.symm ▸ hSV hx : x ∈ Function.support f))))
  let g : ℝ → ℝ := fun t => Real.smoothTransition (2*t/a)
  have hg : g 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  have hfc : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    rwa [hf]
  refine ⟨g ∘ f,?_,hfc.comp_left hg,?_,?_⟩
  · have hg' : ContDiff ℝ ∞ g :=
      Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2*t/a))
    exact hg'.comp hs
  · refine (tsupport_comp_subset hg f).trans ?_
    rw [tsupport,hf]
    exact hVU.trans interior_subset
  · intro x hx
    have hlt : a/2 < f x := (half_lt_self ha).trans_le (hl _ hx)
    filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by
      change a/2 < f y at hy
      linarith))

theorem critical_local {C : Chart n m} (hs : C.K ⊆ O)
    {χ : Base n m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hi : tsupport χ ⊆ interior C.K)
    (ha : Smooth O a) (hz : ZeroOnCritical C.phase a) :
    Reduced O C.phase (localize χ a) := by
  obtain ⟨β,hβ,_,hB,h1⟩ := smooth_mask (show IsCompact (tsupport χ) from hc)
    (U := C.K) (fun _ hx => mem_interior_iff_mem_nhds.mp (hi hx))
  have hsupp (p : Param n m) : β p.2 • localize χ a p = localize χ a p := by
    by_cases h : p.2 ∈ tsupport χ
    · rw [show β p.2 = 1 from (h1 _ h).eq_of_nhds,one_smul]
    · rw [localize,image_eq_zero_of_notMem_tsupport h,zero_smul,smul_zero]
  let A : Vanishing C := ⟨localize χ a,(ha.localize hχ).smooth,hz.localize χ,β,hβ,hB,hsupp⟩
  exact ⟨A.lower,⟨A.lower_consistent.1,C.K,hs,C.compact,A.lower_consistent.2⟩,
    fun _ hh x => A.gain x hh⟩

theorem gradient_slice (hφ : ContDiff ℝ ∞ φ) (x : Variables n) (y : Variables m) (i : Fin m) :
    fderiv ℝ (fun z => φ (x,z)) y (axis i) = gradient φ (x,y) i := by
  let f (z : Variables m) := (x,z)
  have he := ((hφ.differentiable (by simp)) (f y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [show fderiv ℝ (fun z => φ (x,z)) y = _ from he.fderiv]
  rfl

theorem Smooth.slice_derivative (ha : Smooth O a) (h : ℝ) (x : Variables n) (i : Fin m) :
    slice (Critical.transverse i a) h x = directional (slice a h x) (axis i) := by
  funext y
  let f (z : Variables m) := (h,x,z)
  have he := ((ha.smooth.differentiable (by simp)) (f y)).hasFDerivAt.comp y
    ((hasFDerivAt_const h y).prodMk ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))
  rw [directional,show fderiv ℝ (slice a h x) y = _ from he.fderiv]
  rfl

theorem reduced_gradient (hφ : ContDiff ℝ ∞ φ) (ha : Smooth O a) (i : Fin m) :
    Reduced O φ (localize (fun q => gradient φ q i) a) := by
  obtain ⟨K,hK,hc,h⟩ := (ha.transverse i).compact
  let b (p : Param n m) := Complex.I * transverse i a p
  have hb : Smooth O b :=
    ⟨contDiff_const.mul (ha.transverse i).smooth,K,hK,hc,
      fun p hp => by simp [b,h p hp]⟩
  refine ⟨b,hb,?_⟩
  intro t ht x
  have hp : ContDiff ℝ ∞ (fun z => φ (x,z)) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have he := Nonstationary.one_step volume hp (ha.slice_smooth t x) (ha.slice_compact t x)
    ht (axis i)
  simp_rw [gradient_slice hφ] at he
  rw [← ha.slice_derivative] at he
  have hi : phaseIntegral φ b t x = Complex.I * phaseIntegral φ (transverse i a) t x := by
    simp only [phaseIntegral,osc,slice,b,mul_assoc,integral_const_mul]
  rw [hi,← mul_assoc,mul_comm (t : ℂ)]
  exact he

theorem noncritical_local (hφ : ContDiff ℝ ∞ φ) {χ : Base n m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {i : Fin m} {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ x ∈ tsupport χ, δ ≤ (gradient φ x i)^2) (ha : Smooth O a) :
    Reduced O φ (localize χ a) := by
  let g (x : Base n m) := gradient φ x i
  have hg : ContDiff ℝ ∞ g := contDiff_pi.mp (gradient_smooth hφ) i
  let β (x : Base n m) := g x * reciprocalAway δ (g x ^ 2)
  have hβ : ContDiff ℝ ∞ β := hg.mul
    ((Nonstationary.reciprocalAway_smooth δ).comp (hg.pow 2))
  have he : localize χ a = localize g (localize β (localize χ a)) := by
    funext p
    by_cases h : p.2 ∈ tsupport χ
    · change _ = g p.2 • (g p.2 * reciprocalAway δ (g p.2 ^ 2)) • localize χ a p
      rw [smul_smul,← mul_assoc,← pow_two,
        Nonstationary.reciprocalAway_eq hd (hl _ h),one_smul]
    · simp [localize,image_eq_zero_of_notMem_tsupport h]
  rw [he]
  exact reduced_gradient hφ ((ha.localize hχ).localize hβ) i


/-- The differentials of the phase equations are independent at every
critical point, allowing arbitrary degeneracies in the auxiliary Hessian. -/
def Regular (O : Set (Base n m)) (φ : Base n m → ℝ) : Prop :=
  ∀ x ∈ O, gradient φ x = 0 → Function.Surjective (fderiv ℝ (gradient φ) x)

theorem local_reduce (hφ : ContDiff ℝ ∞ φ) (ho : IsOpen O) (hr : Regular O φ)
    (x : Base n m) (hx : x ∈ O) :
    ∃ χ : Base n m → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 x] 1 ∧
      ∀ a, Smooth O a → ZeroOnCritical φ a → Reduced O φ (localize χ a) := by
  by_cases hz : gradient φ x = 0
  · obtain ⟨C,hC,hK,hO⟩ := chart_exists hφ hz (hr x hx hz) (ho.mem_nhds hx)
    obtain ⟨χ,hχ,hc,hi,he⟩ := smooth_mask (isCompact_singleton (x := x)) (U := interior C.K)
      (by simpa using isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK))
    subst φ
    exact ⟨χ,hχ,he _ (mem_singleton x),fun _ => critical_local hO hχ hc hi⟩
  · obtain ⟨i,hi⟩ : ∃ i, gradient φ x i ≠ 0 :=
      not_forall.mp (fun h => hz (funext h))
    obtain ⟨δ,hd,hl⟩ := exists_between (sq_pos_of_ne_zero hi)
    let U := {y | δ < (gradient φ y i)^2}
    have hu : U ∈ 𝓝 x :=
      (((contDiff_pi.mp (gradient_smooth hφ) i).pow 2).continuous.continuousAt).eventually
        (lt_mem_nhds hl)
    obtain ⟨χ,hχ,_,hs,he⟩ := smooth_mask (isCompact_singleton (x := x)) (U := U) (by simpa)
    exact ⟨χ,hχ,he _ (mem_singleton x),fun _ ha _ =>
      noncritical_local hφ hχ (i := i) hd (fun _ hy => le_of_lt (hs hy)) ha⟩

end BerryTabor.Critical
