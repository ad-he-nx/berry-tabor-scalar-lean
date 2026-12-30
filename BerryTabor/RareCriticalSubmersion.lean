module

public import BerryTabor.MorseInverse
public import BerryTabor.RareCritical
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-!
# Local coordinates furnished by a regular phase

At a critical point the ordinary full-rank condition on the auxiliary
gradient gives coordinates for the amplitude division theorem. The
complementary coordinates are kept fixed. A smooth extension of the
local inverse is used only to avoid choices of partial domains.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

variable {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem near_smooth {f : E → E} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨V,hV,hXV,hVU,_⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨b,hb,hs,hr⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  have ha : 0 < b x := lt_of_le_of_ne (hr (mem_range_self x)).1
    (Ne.symm (show b x ≠ 0 from (hb.symm ▸ hXV (mem_singleton x) : x ∈ Function.support b)))
  let c : E → ℝ := fun y => Real.smoothTransition (2*b y / b x)
  have hc : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).div_const _)
  refine ⟨fun y => c y • f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ closure V
    · exact hc.contDiffAt.smul (hu (hVU hy))
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
    have hz' : b z = 0 := by
      by_contra he
      exact hz (subset_closure (hb ▸ (show z ∈ Function.support b from he)))
    simp only [c,hz',mul_zero,zero_div,Real.smoothTransition.zero_of_nonpos le_rfl,zero_smul]
  · filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self ha))]
      with y hy
    have he : c y = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by
      change b x / 2 < b y at hy
      linarith))
    rw [he,one_smul]

theorem replace_of_surjective {f : E → V} (hf : ContDiff ℝ ∞ f)
    {a : E} (hz : f a = 0) (hd : Function.Surjective (fderiv ℝ f a)) :
    ∃ G : E × V → E, ContDiff ℝ ∞ G ∧
      ∀ᶠ x in 𝓝 a, G (x,f x) = x ∧ f (G (x,0)) = 0 := by
  let D := fderiv ℝ f a
  obtain ⟨R,hR⟩ := D.exists_rightInverse_of_surjective (D.range_eq_top_of_surjective hd)
  have hR' (v : V) : D (R v) = v := DFunLike.congr_fun hR v
  let H : E → E := fun u => u + R (f (a+u) - D u)
  have hh : ContDiff ℝ ∞ H :=
    contDiff_id.add (R.contDiff.comp ((hf.comp (contDiff_const.add contDiff_id)).sub D.contDiff))
  have h0 : H 0 = 0 := by simp [H,hz]
  have h1 : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    have hv : HasFDerivAt (fun u => f (a+u)) D 0 := by
      have hu := ((hf.differentiable (by simp)) (a+0)).hasFDerivAt.comp (0:E)
        ((hasFDerivAt_id (0:E)).const_add a)
      simpa only [add_zero,Function.comp_def,D,ContinuousLinearMap.comp_id] using hu
    have hr := R.hasFDerivAt.comp (0:E) (hv.sub (D.hasFDerivAt (x := 0)))
    have he := (hasFDerivAt_id (0:E)).add hr
    simpa only [H,Function.comp_def,sub_self,ContinuousLinearMap.comp_zero,add_zero] using! he
  obtain ⟨e,he,hs,hi⟩ := Morse.near_identity (Eventually.of_forall fun _ => hh.contDiffAt) h0 h1
  obtain ⟨g,hg,hge⟩ := near_smooth hi
  let p : E × V → E := fun q => q.1 - a + R (q.2 - D (q.1 - a))
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  refine ⟨fun q => a + g (p q),contDiff_const.add (hg.comp hp),?_⟩
  have ht : (0:E) ∈ e.target := by
    have h := e.map_source hs
    rwa [he,h0] at h
  have ht' : Tendsto (fun x => p (x,0)) (𝓝 a) (𝓝 0) := by
    have h := (hp.continuous.comp (continuous_id.prodMk (continuous_const (y := (0:V))))).tendsto a
    simpa only [Function.comp_def,id_eq,p,sub_self,map_zero,sub_zero,add_zero] using h
  have hv : Tendsto (fun x => x-a) (𝓝 a) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := a))).tendsto a
  have hm : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [h0] using hh.continuous.tendsto 0
  filter_upwards [ht'.eventually hge,ht'.eventually (e.open_target.mem_nhds ht),
    hv.eventually (e.open_source.mem_nhds hs),(hm.comp hv).eventually hge] with x hx hx' hy hy'
  constructor
  · have hi : p (x,f x) = H (x-a) := by simp only [p,H,add_sub_cancel]
    change a + g (p (x,f x)) = x
    rw [hi,show g (H (x-a)) = e.symm (H (x-a)) from hy',← he,e.left_inv hy,add_sub_cancel]
  · have hu (u : E) : D (H u) = f (a+u) := by
      dsimp only [H]
      rw [map_add,hR',add_sub_cancel]
    change f (a + g (p (x,0))) = 0
    rw [show g (p (x,0)) = e.symm (p (x,0)) from hx,← hu,← he,e.right_inv hx',
      show p (x,0) = x-a + R (0 - D (x-a)) from rfl,map_add,hR']
    abel

variable {m n : ℕ}

theorem chart_exists {φ : Base n m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {a : Base n m} (hz : gradient φ a = 0)
    (hd : Function.Surjective (fderiv ℝ (gradient φ) a))
    {O : Set (Base n m)} (ho : O ∈ 𝓝 a) :
    ∃ C : Chart n m, C.phase = φ ∧ C.K ∈ 𝓝 a ∧ C.K ⊆ O := by
  obtain ⟨G,hG,hg⟩ := replace_of_surjective (gradient_smooth hφ) hz hd
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ho hg)
  let C : Chart n m :=
    ⟨φ,hφ,Metric.closedBall a r,isCompact_closedBall _ _,G,hG,
      fun x hx => (hb hx).2.1,fun x hx => (hb hx).2.2⟩
  exact ⟨C,rfl,Metric.closedBall_mem_nhds _ hr,fun x hx => (hb hx).1⟩

end BerryTabor.Critical
