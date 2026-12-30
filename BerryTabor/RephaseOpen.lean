module

public import BerryTabor.RephaseRelay
public import BerryTabor.UnityInsert

@[expose] public section


/-!
# Canonical position maps project neighborhoods onto neighborhoods

Variation of both action and angle is essential here. A single
Lagrangian fiber need not project regularly to physical space.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p : E d × E d → E d} {a : E d × E d}

theorem symplectic_bijective {A B : E d × E d →L[ℝ] E d}
    (h : Symplectic A B) : Function.Bijective (A.prod B).toLinearMap := by
  have hi : Function.Injective (A.prod B).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    have hu : A z = 0 := congrArg Prod.fst hz
    have hv : B z = 0 := congrArg Prod.snd hz
    have h₁ := h z (0,z.1)
    have h₂ := h z (z.2,0)
    simp only [hu,hv,inner_zero_left,inner_zero_right,sub_zero,zero_sub,zero_eq_neg] at h₁ h₂
    exact Prod.ext (inner_self_eq_zero.mp h₁.symm) (inner_self_eq_zero.mp h₂)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem projected (hc : ∀ᶠ u in 𝓝 a, CanonicalAt q p u)
    {P : E d → Prop} (hu : ∀ᶠ u in 𝓝 a, P (q u)) : ∀ᶠ x in 𝓝 (q a), P x := by
  let f (z : E d × E d) := (q z,p z)
  have h := hc.self_of_nhds
  let T := (LinearEquiv.ofBijective _ (symplectic_bijective h.2.2)).toContinuousLinearEquiv
  have hs : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ f u :=
    hc.mono fun _ hv => hv.1.prodMk hv.2.1
  have hd : HasFDerivAt f T.toContinuousLinearMap a :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt).prodMk
      (h.2.1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e,he,hx,_⟩ := near_equiv hs hd
  have hy : f a ∈ e.target := by rw [← he]; exact e.map_source hx
  have ht := (e.continuousAt_symm hy).tendsto
  rw [show e.symm (f a) = a by rw [← he,e.left_inv hx]] at ht
  have hj : Tendsto (fun x => (x,p a)) (𝓝 (q a)) (𝓝 (f a)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [hj.eventually (ht.eventually hu),
    hj.eventually (e.open_target.eventually_mem hy)] with x hw hv
  have hi := e.right_inv hv
  rw [he] at hi
  exact (show q (e.symm (x,p a)) = x from congrArg Prod.fst hi) ▸ hw

theorem half_inverse {F G : E d → E d} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    {x : E d} (hi : ∀ᶠ u in 𝓝 x, G (F u) = u) :
    half F x * half G (F x) = 1 := by
  have he := ((hg.differentiable (by simp)) (F x)).hasFDerivAt.comp x
    ((hf.differentiable (by simp)) x).hasFDerivAt
  have hx : G ∘ F =ᶠ[𝓝 x] id := hi
  have ht := congrArg (fun T : E d →L[ℝ] E d => T.det)
    ((he.congr_of_eventuallyEq hx.symm).unique (hasFDerivAt_id x))
  change LinearMap.det ((fderiv ℝ G (F x)).toLinearMap.comp (fderiv ℝ F x).toLinearMap) =
    LinearMap.det LinearMap.id at ht
  rw [LinearMap.det_comp,LinearMap.det_id,mul_comm] at ht
  rw [half,half,← Complex.ofReal_mul,← Real.sqrt_mul (abs_nonneg _),← abs_mul]
  change ((Real.sqrt |LinearMap.det (fderiv ℝ F x).toLinearMap *
    LinearMap.det (fderiv ℝ G (F x)).toLinearMap| : ℝ) : ℂ) = _
  rw [ht,abs_one,Real.sqrt_one,Complex.ofReal_one]

end BerryTabor.Canonical.Transport.Rephase
