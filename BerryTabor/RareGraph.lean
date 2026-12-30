module

public import BerryTabor.RareRapidBands

@[expose] public section


/-!
# A compact graph embedding supplies the discrete physical spectrum

For a semibounded self-adjoint operator the graph map (x, P x) ↦
P x + (1 − m)x is bounded below. Its range is closed. Self-adjointness
excludes any nonzero vector orthogonal to its range, so the map is
bijective. Composing its inverse with the compact projection to x
gives the compact resolvent.
-/

open Filter Set Topology
open scoped ComplexConjugate NNReal

noncomputable section

namespace BerryTabor.Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Lower bound in the sense of quadratic forms on the operator domain. -/
def Semibounded (P : Y →ₗ.[ℂ] Y) (m : ℝ) : Prop :=
  ∀ x : P.domain, m * ‖(x:Y)‖^2 ≤ (inner ℂ (x:Y) (P x)).re

def graphProjection (P : Y →ₗ.[ℂ] Y) : P.graph →L[ℂ] Y :=
  (ContinuousLinearMap.fst ℂ Y Y).comp P.graph.subtypeL

def shifted (P : Y →ₗ.[ℂ] Y) (c : ℝ) : P.graph →L[ℂ] Y :=
  (ContinuousLinearMap.snd ℂ Y Y).comp P.graph.subtypeL + (c:ℂ) • graphProjection P

variable {P : Y →ₗ.[ℂ] Y} {m : ℝ}

theorem Semibounded.lower (hm : Semibounded P m) (x : P.domain) :
    ‖(x:Y)‖ ≤ ‖P x + (((1-m:ℝ):ℂ)) • (x:Y)‖ := by
  by_cases hx : (x:Y) = 0
  · rw [hx,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  let y : Y := P x + (((1-m:ℝ):ℂ)) • (x:Y)
  refine le_trans ?_ ((Complex.re_le_norm (inner ℂ (x:Y) y)).trans (norm_inner_le_norm _ _))
  unfold y
  rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Complex.add_re,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  linarith [hm x]

theorem Semibounded.antilipschitz (hm : Semibounded P m) :
    AntilipschitzWith (⟨1+|1-m|,by positivity⟩ : ℝ≥0) (shifted P (1-m)) := by
  refine ContinuousLinearMap.antilipschitz_of_bound _ fun p => ?_
  obtain ⟨x,hx⟩ := P.mem_graph_iff'.mp p.property
  change ‖p.val‖ ≤ (1+|1-m|) * ‖p.val.2 + (((1-m:ℝ):ℂ)) • p.val.1‖
  rw [← hx,Prod.norm_def]
  let y : Y := P x + (((1-m:ℝ):ℂ)) • (x:Y)
  change max ‖(x:Y)‖ ‖P x‖ ≤ (1+|1-m|) * ‖y‖
  have hh : ‖(x:Y)‖ ≤ ‖y‖ := hm.lower x
  apply max_le
  · exact hh.trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg _)))
  calc
    ‖P x‖ = ‖y - (((1-m:ℝ):ℂ)) • (x:Y)‖ := by unfold y; rw [add_sub_cancel_right]
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (abs_nonneg _))

variable [CompleteSpace Y]

theorem Semibounded.orthogonal (hm : Semibounded P m) (hp : IsSelfAdjoint P) :
    (LinearMap.range (shifted P (1-m)).toLinearMap)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  let c : ℂ := ((1-m:ℝ):ℂ)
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
    have h := hm.lower x
    change ‖(x:Y)‖ ≤ ‖P x + c • (x:Y)‖ at h
    change (x:Y) = y at hx
    change P x = (-c) • y at hx'
    simpa [hx,hx',neg_smul] using h
  exact norm_le_zero_iff.mp hb

theorem Semibounded.resolvent (hm : Semibounded P m) (hp : IsSelfAdjoint P)
    (hc : IsCompactOperator (graphProjection P)) :
    ∃ K : Y →L[ℂ] Y, Inverts P (1-m) K := by
  have hclosed : IsClosed (P.graph : Set (Y × Y)) := hp.isClosed
  let : CompleteSpace P.graph := hclosed.isComplete.completeSpace_coe
  let T := shifted P (1-m)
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
  have hv : p.val.2 + (((1-m:ℝ):ℂ)) • p.val.1 = y := V.apply_symm_apply y
  rw [← hx] at hv
  exact hv

end BerryTabor.Toroidal
