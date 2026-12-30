module

public import BerryTabor.MatchingLocalFourierFamilyTrim
public import BerryTabor.MatchingLocalFourierFamilyOrder

@[expose] public section


/-!
# Uniform local action on a family of Lagrangian columns

The output preserves the auxiliary support of the input pointwise for
positive semiclassical parameters. One smooth amplitude works for the
whole family and every order of the physical Hilbert norm estimate.
-/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instUniformFamilyCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instUniformFamilyProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {q : ℝ → Point d → Angle d → ℂ}
    {I U : Vec d →L[ℂ] Y} {f : SquareCut (Angle d)}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι : Type} {ν : ι → Measure Z}
    [∀ i, IsLocallyFiniteMeasure (ν i)]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ} {b : Left.Data d → ℂ}
    {K : Set (E d)}

theorem RapidAction.uniform (S : RapidAction P q I U f) (F : Family ν)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed)
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hK : IsCompact K) (hU : LocalOutput U K)
    (hmatch : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ∀ ξ, q h (coord d ξ) (torus x) = b (h,x,ξ))
    {o : Point d} (hi : K ⊆ interior (cell o)) (hin : Footprint a ⊆ K)
    (hf : ∀ x ∈ Footprint a, f.val (torus x) = 1) :
    ∃ c : Left.Params d Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      Footprint c ⊆ interior (cell o) ∧ SliceSupported a c ∧
      (∀ x z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,z) = b (0,x,ξ)*a (0,x,z)) ∧
      ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∃ y : Y,
        (I (chartVector o (Left.packet (ν i) φ a h)), y) ∈ (P h).graph ∧
          ‖y - U (chartVector o (Left.packet (ν i) φ c h))‖ ≤ B*h^N := by
  have hp : Polynomial K b := by
    obtain ⟨m,D,hD,hd⟩ := S.polynomial
    refine ⟨m,D,hD,?_⟩
    filter_upwards [hd,hmatch] with h hg hq
    intro x hx k
    rw [← hq x hx,momentum,ContinuousLinearEquiv.apply_symm_apply]
    exact hg _ _
  obtain ⟨r,hr,hcell⟩ := patch_radius hK hi
  obtain ⟨p,hp,hcp,hsp,hp0,he⟩ := F.compose_unbounded hφ ha hca hb hK hp
  obtain ⟨c,hc,hcc,hc',hz,hce⟩ := trim_support hp hcp hK hi
  refine ⟨c,hc,hcc,hc',fun h hh z ha x => hz _ (hsp h hh z ha x),?_,?_⟩
  · intro x z ξ hξ
    by_cases hx : x ∈ K
    · exact (hce _ _ hx _).trans (hp0 x (.inl hx) z ξ hξ)
    have h₀ (z) : a (0,x,z) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hn => hx (hin ⟨_,hn,rfl⟩))
    rw [h₀,mul_zero]
    apply hz
    rw [hp0 x (.inr h₀) z ξ hξ,h₀,mul_zero]
  intro N
  obtain ⟨A,hA,hv⟩ := F.placed_cut hφ ha hca (hin.trans hi) f S.smooth hf
  obtain ⟨M,hM,hm⟩ := he r hr N
  obtain ⟨D,hD,hd⟩ := S.graph hs N
  refine ⟨(M+D)*(A+1),by positivity,?_⟩
  filter_upwards [hd,hmatch,hm,self_mem_nhdsWithin] with h hh hq he (ht : 0 < h)
  intro i
  obtain ⟨u,hu,hl,hu',he'⟩ := hv i h
  obtain ⟨w,_,_,hw,hw'⟩ := placed (ν i) hφ hc hcc hc' h
  have hw'' (x) (hx : x ∈ K) : w (torus x) = Left.packet (ν i) φ p h x := by
    rw [hw,rep_torus (interior_subset (hi hx))]
    simp only [Left.packet,Left.wave,hce h x hx]
  obtain ⟨R,hR,hr⟩ := hh
  obtain ⟨z,hz,hz'⟩ := hr u hu
  let v := asComplex f S.smooth * u
  have hvsm : ContDiff ℝ ∞ (v ∘ project) := (Complex.ofRealCLM.contDiff.comp S.smooth).mul hu
  have hb' : ‖U (vector (z-w))‖ ≤ M*h^N*(‖v‖+1) := by
    refine hU (z-w) _ (by positivity) ?_
    intro x hx
    rw [ContinuousMap.sub_apply,hz',hw'' x hx]
    exact he i x hx (q h) (hq x hx) v hvsm o hl (hcell x hx)
  rw [vector_sub,map_sub] at hb'
  have hu'' := (vector_bound u (norm_nonneg _) u.norm_coe_le_norm).trans hu'
  have ht' := (R.le_opNorm _).trans (mul_le_mul hR hu'' (norm_nonneg _) (by positivity))
  rw [he',hw']
  refine ⟨_,hz,?_⟩
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hb' ht').trans ?_)
  have hv' : ‖v‖ ≤ A := (cut_norm_le f S.smooth u).trans hu'
  linarith only [mul_le_mul_of_nonneg_left hv' (show 0 ≤ M*h^N by positivity),
    mul_nonneg hD (pow_nonneg ht.le N)]

end BerryTabor.Toroidal.FourierLocal
