module

public import BerryTabor.MatchingLocalFourierLower

@[expose] public section


/-!
# Resolvents from a coercive half-line

The range argument from RareGraph also works when the lower form
bound has not yet been established. We use its norm inequality as
the starting point and recover a lower form bound from the basis.
-/

open Filter Set Topology
open scoped ComplexConjugate NNReal

noncomputable section

namespace BerryTabor.Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : Y →ₗ.[ℂ] Y} {m R : ℝ}

def Coercive (P : Y →ₗ.[ℂ] Y) (m : ℝ) :=
  ∀ x : P.domain, ‖(x:Y)‖ ≤ ‖P x + (m:ℂ) • (x:Y)‖

theorem Coercive.antilipschitz (hm : Coercive P m) :
    AntilipschitzWith (⟨1+|m|,by positivity⟩ : ℝ≥0) (shifted P m) := by
  refine ContinuousLinearMap.antilipschitz_of_bound _ fun p => ?_
  obtain ⟨x,hx⟩ := P.mem_graph_iff'.mp p.property
  change ‖p.val‖ ≤ (1+|m|) * ‖p.val.2 + (((m:ℝ):ℂ)) • p.val.1‖
  rw [← hx,Prod.norm_def]
  let y : Y := P x + (((m:ℝ):ℂ)) • (x:Y)
  change max ‖(x:Y)‖ ‖P x‖ ≤ (1+|m|) * ‖y‖
  have hh : ‖(x:Y)‖ ≤ ‖y‖ := hm x
  apply max_le
  · exact hh.trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg _)))
  calc
    ‖P x‖ = ‖y - (((m:ℝ):ℂ)) • (x:Y)‖ := by unfold y; rw [add_sub_cancel_right]
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (abs_nonneg _))

variable [CompleteSpace Y]

theorem Coercive.orthogonal (hm : Coercive P m) (hp : IsSelfAdjoint P) :
    (LinearMap.range (shifted P m).toLinearMap)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  let c : ℂ := ((m:ℝ):ℂ)
  have he (x : P.domain) : inner ℂ ((-c) • y) (x:Y) = inner ℂ y (P x) := by
    have hh : inner ℂ y (P x + c • (x:Y)) = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ y).mp hy _
        ⟨⟨_,P.mem_graph x⟩,rfl⟩)
    rw [inner_add_right,inner_smul_right] at hh
    rw [inner_smul_left,map_neg,show conj c = c from Complex.conj_ofReal _,neg_mul]
    exact (eq_neg_of_add_eq_zero_left hh).symm
  have hy' := LinearPMap.mem_adjoint_domain_of_exists (T := P) y ⟨_,he⟩
  have hh := LinearPMap.adjoint_apply_eq hp.dense_domain ⟨y,hy'⟩ he
  have hgraph := P.adjoint.mem_graph ⟨y,hy'⟩
  rw [hh] at hgraph
  change (y,(-c) • y) ∈ P.adjoint.graph at hgraph
  rw [LinearPMap.isSelfAdjoint_def.mp hp] at hgraph
  obtain ⟨x,hx,hx'⟩ := P.mem_graph_iff.mp hgraph
  have hb : ‖y‖ ≤ 0 := by
    have h := hm x
    change ‖(x:Y)‖ ≤ ‖P x + c • (x:Y)‖ at h
    change (x:Y) = y at hx
    change P x = (-c) • y at hx'
    simpa [hx,hx',neg_smul] using h
  exact norm_le_zero_iff.mp hb

theorem Coercive.resolvent (hm : Coercive P m) (hp : IsSelfAdjoint P)
    (hc : IsCompactOperator (graphProjection P)) :
    ∃ K : Y →L[ℂ] Y, Inverts P m K := by
  have hclosed : IsClosed (P.graph : Set (Y × Y)) := hp.isClosed
  let : CompleteSpace P.graph := hclosed.isComplete.completeSpace_coe
  let T := shifted P m
  have ht := hm.antilipschitz
  have hr : IsClosed (↑(LinearMap.range T.toLinearMap) : Set Y) :=
    ht.isClosed_range T.uniformContinuous
  let : CompleteSpace (LinearMap.range T.toLinearMap) := hr.isComplete.completeSpace_coe
  have hs : LinearMap.range T.toLinearMap = ⊤ := Submodule.orthogonal_eq_bot_iff.mp (hm.orthogonal hp)
  let V := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr ht.injective) hs
  let K := (graphProjection P).comp V.symm.toContinuousLinearMap
  refine ⟨K,inverts_of_right hp (hc.comp_clm V.symm.toContinuousLinearMap) ?_⟩
  intro y
  let p := V.symm y
  obtain ⟨x,hx⟩ := P.mem_graph_iff'.mp p.property
  have he : K y = (x:Y) := congrArg Prod.fst hx.symm
  have hd : K y ∈ P.domain := he.symm ▸ x.property
  refine ⟨hd,?_⟩
  have eq : (⟨K y,hd⟩ : P.domain) = x := Subtype.ext he
  rw [eq,he]
  have hv : p.val.2 + (((m:ℝ):ℂ)) • p.val.1 = y := V.apply_symm_apply y
  rw [← hx] at hv
  exact hv

theorem compactGraph_of_coercive (hp : IsSelfAdjoint P)
    (hc : IsCompactOperator (graphProjection P)) (h : ∀ t ≥ R, Coercive P t) :
    CompactGraph P := by
  obtain ⟨K,hK⟩ := (h R le_rfl).resolvent hp hc
  obtain ⟨ι,b,q,hb⟩ := hK.realBasis
  have he (i) : -R ≤ q i := by
    obtain ⟨hx,hx'⟩ := hb i
    by_contra! hlt
    have hu := h (-q i) (by linarith) ⟨b i,hx⟩
    change ‖b i‖ ≤ ‖P ⟨b i,hx⟩ + ((-q i:ℝ):ℂ) • b i‖ at hu
    simp [hx',Complex.ofReal_neg,neg_smul,b.orthonormal.norm_eq_one] at hu
    exact not_le.mpr zero_lt_one hu
  have hf (t) : {i | q i ≤ t}.Finite := by
    refine (hK.finite_window b q hb (max t R)).subset ?_
    intro i hi
    exact abs_le.mpr ⟨(neg_le_neg (le_max_right t R)).trans (he i),
      le_trans hi (le_max_left _ _)⟩
  let D : DiscreteBasis P := ⟨ι,b,q,fun i => (hb i).choose,fun i => (hb i).choose_spec,hf⟩
  exact ⟨hp,D.semibounded hp,hc⟩

namespace FourierFrame
variable {J κ E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F : FourierFrame J κ Y E) {q : J → κ → ℝ}

theorem graph_of_lower (hp : IsSelfAdjoint P) (he : F.Estimate P q (1/64))
    (hf : ∀ j t, {k | q j k ≤ t}.Finite) : CompactGraph P := by
  choose L hL using fun j => lower_bound (hf j)
  obtain ⟨M,hM⟩ := Finite.exists_le (fun j => -L j)
  refine compactGraph_of_coercive (R := max (2*M) 8) hp (F.compact hp he hf) ?_
  intro t ht
  exact F.coercive he (M := M) (fun j k => (neg_le.mpr (hM j)).trans (hL j k))
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)

end FourierFrame
end BerryTabor.Toroidal
