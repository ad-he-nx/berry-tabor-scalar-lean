module

public import BerryTabor.CanonicalClosed
public import BerryTabor.MatchingWaveTorus
public import BerryTabor.ConcentrationHarmonicBase

@[expose] public section


/-!
# Periods of a closed form in action-angle coordinates

On the cover of a unit-period torus times an open convex action domain,
the derivative of a primitive is invariant under every deck translation.
The difference of translated primitives is therefore a constant. These
constants form a homomorphism of the lattice, and each can be computed
by an integral along a straight lift of the corresponding torus cycle.
-/

noncomputable section

namespace BerryTabor.Canonical
open Set Filter Topology IntegralActions
open Toroidal (integerAction integerAction_add integerAction_coord)
open Rare.Box (Label)
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Set (Space d)}
    {α : Space d × Space d → (Space d × Space d →L[ℝ] ℝ)}
    {S : Space d × Space d → ℝ} {P : Label d →+ ℝ}

/-- The periods of any primitive are independent of the lifted angle
and the action. The action domain may even be empty. -/
theorem periods_of_primitive (ho : IsOpen D) (hc : Convex ℝ D)
    (hS : ∀ p ∈ univ ×ˢ D, HasFDerivAt S (α p) p)
    (ht : ∀ z : Label d, ∀ x J, J ∈ D →
      α (x + (integerAction d z : Space d), J) = α (x,J)) :
    ∃ P : Label d →+ ℝ, ∀ z x J, J ∈ D →
      S (x + (integerAction d z : Space d), J) - S (x,J) = P z := by
  rcases D.eq_empty_or_nonempty with hD | ⟨J₀,h₀⟩
  · exact ⟨0,fun _ _ _ h => (hD ▸ h : _ ∈ (∅ : Set (Space d))).elim⟩
  let U : Set (Space d × Space d) := univ ×ˢ D
  let T (z : Label d) (p : Space d × Space d) := S (p + ((integerAction d z : Space d),0))
  have hd (z) (p) (hp : p ∈ U) : HasFDerivAt (T z) (α p) p := by
    apply (hasFDerivAt_comp_add_right _).mpr
    rcases p with ⟨x,J⟩
    rw [Prod.mk_add_mk,add_zero,← ht z x J hp.2]
    exact hS _ ⟨mem_univ _,hp.2⟩
  have he (z) : ∃ c : ℝ, ∀ x J, J ∈ D →
      S (x + (integerAction d z : Space d), J) - S (x,J) = c := by
    obtain ⟨c,hc'⟩ := (isOpen_univ.prod ho).exists_eq_add_of_fderiv_eq
      (convex_univ.prod hc).isPreconnected
      (show DifferentiableOn ℝ (T z) U from
        fun p hp => (hd z p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => (hS p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => (hd z p hp).fderiv.trans (hS p hp).fderiv.symm)
    refine ⟨c,fun x J hJ => ?_⟩
    have H := hc' (show (x,J) ∈ U from ⟨mem_univ _,hJ⟩)
    simp only [T,Prod.mk_add_mk,add_zero] at H
    exact sub_eq_iff_eq_add'.mpr H
  choose c h using he
  have hadd (z w : Label d) : c (z+w) = c z + c w := by
    rw [← h (z+w) 0 J₀ h₀,← h z 0 J₀ h₀,← h w (integerAction d z) J₀ h₀,
      integerAction_add,Submodule.coe_add,zero_add,zero_add]
    ring
  have hz : c 0 = 0 := by
    have h' := hadd 0 0
    rw [zero_add] at h'
    linarith
  exact ⟨⟨⟨c,hz⟩,hadd⟩,h⟩

/-- A closed periodic one-form on the cover has a primitive with additive
periods, including derivatives in both the angle and action coordinates. -/
theorem primitive_periods (ho : IsOpen D) (hc : Convex ℝ D)
    (hd : DifferentiableOn ℝ α (univ ×ˢ D))
    (hs : ∀ p ∈ univ ×ˢ D, ∀ u v, fderiv ℝ α p u v = fderiv ℝ α p v u)
    (ht : ∀ z : Label d, ∀ x J, J ∈ D →
      α (x + (integerAction d z : Space d), J) = α (x,J)) :
    ∃ (S : Space d × Space d → ℝ) (P : Label d →+ ℝ),
      (∀ p ∈ univ ×ˢ D, HasFDerivAt S (α p) p) ∧
      ∀ z x J, J ∈ D → S (x + (integerAction d z : Space d), J) - S (x,J) = P z := by
  obtain ⟨S,hS⟩ := (convex_univ.prod hc).exists_forall_hasFDerivAt_of_fderiv_symmetric
    (isOpen_univ.prod ho) hd hs
  obtain ⟨P,hP⟩ := periods_of_primitive ho hc hS ht
  exact ⟨S,P,hS,hP⟩

/-- Integral of the lifted form along a straight lift of the cycle z. -/
def cycleIntegral (α : Space d × Space d → (Space d × Space d →L[ℝ] ℝ))
    (x J : Space d) (z : Label d) : ℝ :=
  ∫ t : ℝ in 0..1, α (x + t • (integerAction d z : Space d), J)
    ((integerAction d z : Space d),0)

theorem period_integral (hd : ContinuousOn α (univ ×ˢ D))
    (hS : ∀ p ∈ univ ×ˢ D, HasFDerivAt S (α p) p)
    (hp : ∀ z x J, J ∈ D → S (x + (integerAction d z : Space d), J) - S (x,J) = P z)
    (x J : Space d) (hJ : J ∈ D) (z : Label d) : cycleIntegral α x J z = P z := by
  let v : Space d := integerAction d z
  let g (t : ℝ) := (x + t • v, J)
  have hg (t : ℝ) : HasDerivAt g (v,0) t :=
    HasDerivAt.prodMk (by simpa using ((hasDerivAt_id' t).smul_const v).const_add x)
      (hasDerivAt_const _ _)
  have hm (t : ℝ) : g t ∈ univ ×ˢ D := ⟨mem_univ _,hJ⟩
  have hc : Continuous (α ∘ g) := hd.comp_continuous
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt) hm
  have he (t : ℝ) : HasDerivAt (S ∘ g) (α (g t) (v,0)) t :=
    (hS _ (hm t)).comp_hasDerivAt t (hg t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => he t) ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  simpa only [cycleIntegral,g,v,Function.comp_apply,one_smul,zero_smul,add_zero] using
    hi.trans (by simpa only [g,v,Function.comp_apply,one_smul,zero_smul,add_zero] using hp z x J hJ)

/-- The origin displacement in action space is specified by the periods
on the positive basis cycles of the unit-period angle torus. -/
def periodOrigin (P : Label d →+ ℝ) : Space d :=
  (coord d).symm fun i => P (Pi.basisFun ℤ (Fin d) i)

theorem periodOrigin_apply (P : Label d →+ ℝ) (i : Fin d) :
    periodOrigin P i = P (Pi.basisFun ℤ (Fin d) i) :=
  congrFun ((coord d).apply_symm_apply (fun j => P (Pi.basisFun ℤ (Fin d) j))) i

theorem periodOrigin_pair (P : Label d →+ ℝ) (z : Label d) :
    ⟪periodOrigin P,(integerAction d z : Space d)⟫ = P z := by
  let e := Pi.basisFun ℤ (Fin d)
  have hz : ∑ i, z i • e i = z := by
    simpa only [e,Pi.basisFun_repr] using e.sum_repr z
  conv_rhs => rw [← hz,map_sum]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hx : (integerAction d z : Space d) i = (z i : ℝ) :=
    congrFun (integerAction_coord d z) i
  rw [Real.inner_apply,hx,periodOrigin_apply,map_zsmul,zsmul_eq_mul,mul_comm]

theorem periods_zero (hp : ∀ i, P (Pi.basisFun ℤ (Fin d) i) = 0) : P = 0 := by
  have h : periodOrigin P = 0 := by
    ext i
    exact (periodOrigin_apply _ i).trans (hp i)
  apply AddMonoidHom.ext
  intro z
  rw [← periodOrigin_pair,h,inner_zero_left]
  rfl

/-- It suffices to check a single set of lifted basis cycles at one base
point to obtain a periodic primitive everywhere. -/
theorem periodic_primitive (ho : IsOpen D) (hc : Convex ℝ D)
    (hd : DifferentiableOn ℝ α (univ ×ˢ D))
    (hs : ∀ p ∈ univ ×ˢ D, ∀ u v, fderiv ℝ α p u v = fderiv ℝ α p v u)
    (ht : ∀ z : Label d, ∀ x J, J ∈ D →
      α (x + (integerAction d z : Space d), J) = α (x,J))
    (x₀ J₀ : Space d) (h₀ : J₀ ∈ D)
    (hz : ∀ i, cycleIntegral α x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0) :
    ∃ S : Space d × Space d → ℝ,
      (∀ p ∈ univ ×ˢ D, HasFDerivAt S (α p) p) ∧
      ∀ z x J, J ∈ D → S (x + (integerAction d z : Space d), J) = S (x,J) := by
  obtain ⟨S,P,hS,hP⟩ := primitive_periods ho hc hd hs ht
  have he : P = 0 := periods_zero fun i =>
    (period_integral hd.continuousOn hS hP x₀ J₀ h₀ _).symm.trans (hz i)
  refine ⟨S,hS,fun z x J hJ => sub_eq_zero.mp ?_⟩
  rw [hP z x J hJ,he]
  rfl

/-- The constant one-form that an origin displacement adds to the
canonical action-angle one-form. -/
def originForm (c : Space d) : Space d × Space d →L[ℝ] ℝ :=
  (innerSL ℝ c).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Subtracting the periods as a constant angular form gives a periodic
primitive. The same displacement works for the whole convex box. -/
theorem normalized_primitive (ho : IsOpen D) (hc : Convex ℝ D)
    (hd : DifferentiableOn ℝ α (univ ×ˢ D))
    (hs : ∀ p ∈ univ ×ˢ D, ∀ u v, fderiv ℝ α p u v = fderiv ℝ α p v u)
    (ht : ∀ z : Label d, ∀ x J, J ∈ D →
      α (x + (integerAction d z : Space d), J) = α (x,J)) :
    ∃ (c : Space d) (S : Space d × Space d → ℝ),
      (∀ x J, J ∈ D → ∀ i, c i = cycleIntegral α x J (Pi.basisFun ℤ (Fin d) i)) ∧
      (∀ p ∈ univ ×ˢ D, HasFDerivAt S (α p - originForm c) p) ∧
      ∀ z x J, J ∈ D → S (x + (integerAction d z : Space d), J) = S (x,J) := by
  obtain ⟨S,P,hS,hP⟩ := primitive_periods ho hc hd hs ht
  let c := periodOrigin P
  refine ⟨c,fun p => S p - originForm c p,fun x J hJ i =>
    (periodOrigin_apply _ _).trans (period_integral hd.continuousOn hS hP x J hJ _).symm,
    fun p hp => (hS p hp).sub (originForm c).hasFDerivAt,?_⟩
  intro z x J hJ
  change S (_,J) - ⟪c,x + (integerAction d z : Space d)⟫ = S (x,J) - ⟪c,x⟫
  rw [inner_add_right,show ⟪c,(integerAction d z : Space d)⟫ = P z from periodOrigin_pair P z,
    sub_eq_iff_eq_add.mp (hP z x J hJ)]
  ring

open Toroidal.Angular (Angle project_surjective)

/-- Two lifts of the same torus angle differ by an integer action. -/
theorem angle_deck {x y : Space d} (he : Toroidal.Angular.project (coord d x) = Toroidal.Angular.project (coord d y)) :
    ∃ z : Label d, x = y + (integerAction d z : Space d) := by
  have hh (i : Fin d) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have hz : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub,sub_eq_zero]
      exact congrFun he i
    simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  choose z hz using hh
  refine ⟨z,?_⟩
  apply (coord d).injective
  rw [map_add,integerAction_coord]
  funext i
  exact (sub_eq_iff_eq_add'.mp (hz i).symm)

/-- A deck-invariant primitive is the lift of a single-valued function
on the action-angle domain. -/
theorem descend_primitive
    (hp : ∀ z x J, J ∈ D → S (x + (integerAction d z : Space d), J) = S (x,J)) :
    ∃ G : Angle d × Space d → ℝ, ∀ x J, J ∈ D → G (Toroidal.Angular.project (coord d x),J) = S (x,J) := by
  choose r hr using project_surjective d
  refine ⟨fun p => S ((coord d).symm (r p.1), p.2),fun x J hJ => ?_⟩
  obtain ⟨z,hz⟩ := angle_deck (x := (coord d).symm (r (Toroidal.Angular.project (coord d x)))) (y := x)
    (by rw [ContinuousLinearEquiv.apply_symm_apply,hr])
  change S ((coord d).symm (r (Toroidal.Angular.project (coord d x))),J) = S (x,J)
  rw [hz,hp z x J hJ]

end BerryTabor.Canonical
