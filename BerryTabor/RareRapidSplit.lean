module

public import BerryTabor.RareRapidHilbert

@[expose] public section


/-!
# Orthogonal projection to a single torus

The action shifts need not agree across charts. The projected Weyl
operator is exactly the one obtained by restricting both shifts and
symbols to that torus, even for infinite angular Fourier series.
-/

open Filter Topology
open scoped lp ContDiff Classical

noncomputable section

namespace BerryTabor.Toroidal

open Symbol

variable {J Λ : Type} (j : J)

def incl (u : Unit × Λ) : J × Λ := (j,u.2)

theorem incl_injective : Function.Injective (incl (Λ := Λ) j) := by
  rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
  simp [incl]

def restrictLp (x : F J Λ) : F Unit Λ :=
  ⟨fun u => x (incl j u),memℓp_gen (((lp.memℓp x).summable (by simp)).comp_injective
    (incl_injective j))⟩

theorem restrictLp_bound (x : F J Λ) : ‖restrictLp j x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul,lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
  exact Summable.tsum_le_tsum_of_inj (incl j) (incl_injective j)
    (fun p _ => by positivity) (fun _ => le_rfl)
    ((lp.memℓp (restrictLp j x)).summable (by simp)) ((lp.memℓp x).summable (by simp))

def piece : F J Λ →L[ℂ] F Unit Λ :=
  LinearMap.mkContinuous
    { toFun := restrictLp j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (restrictLp_bound j)

theorem piece_bound : ‖piece (Λ := Λ) j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (restrictLp_bound j)

theorem piece_e (i : J) (n : Λ) :
    piece j (e i n) = if i = j then e () n else 0 := by
  apply lp.ext
  funext u
  rcases u with ⟨⟨⟩,m⟩
  change e i n (j,m) = _
  by_cases h : i = j
  · subst i; simp [e_apply]
  · simp [e_apply,h,Ne.symm h]

theorem sum_inner_piece [Fintype J] (x y : F J Λ) :
    ∑ i : J, inner ℂ (piece i x) (piece i y) = inner ℂ x y := by
  rw [lp.inner_eq_tsum x y,(lp.summable_inner (𝕜 := ℂ) x y).tsum_prod,tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp.inner_eq_tsum]
  exact (Equiv.uniqueProd Λ Unit).tsum_eq (fun k => inner ℂ (x (i,k)) (y (i,k)))

theorem ext_basis_to {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T U : F J Λ →L[ℂ] Y} (h : ∀ i n, T (e i n) = U (e i n)) : T = U := by
  apply ContinuousLinearMap.ext
  intro x
  have ht := ((basis J Λ).hasSum_repr x).map T T.continuous
  have hu := ((basis J Λ).hasSum_repr x).map U U.continuous
  rw [← ht.tsum_eq,← hu.tsum_eq]
  refine tsum_congr fun ⟨i,n⟩ => ?_
  simp only [Function.comp_apply,map_smul]
  exact congrArg (_ • ·) (h i n)

namespace RapidModes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (θ : ℝ → J → E)

def solo (a : Modes J E L) : Modes Unit E L := fun _ => a j

def soloθ : ℝ → Unit → E := fun h _ => θ h j

theorem rapid_solo {a : Modes J E L} (ha : RapidModes a) : RapidModes (solo j a) where
  good k := ⟨fun _ => (ha.good k).smooth j,fun _ => (ha.good k).compact j⟩
  decay n N := by
    obtain ⟨C,hC,h⟩ := ha.decay n N
    exact ⟨C,hC,fun _ => h j⟩

variable [Fintype J]

theorem piece_cut {χ : J → E → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (χ i))
    (hc : ∀ i, HasCompactSupport (χ i)) (K : ℕ) (h : ℝ) (x : F J L) :
    piece j (actionCut θ K χ h x) =
      actionCut (soloθ j θ) K (fun _ => χ j) h (piece j x) := by
  suffices he : (piece (Λ := L) j).comp (actionCut θ K χ h) =
      (actionCut (soloθ j θ) K (fun _ => χ j) h).comp (piece j) from
    DFunLike.congr_fun he x
  apply ext_basis_to
  intro i n
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    actionCut_apply θ hs hc,map_smul,piece_e]
  split
  · subst i
    rw [actionCut_apply _ (fun _ => hs j) (fun _ => hc j)]
    rfl
  · simp

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem piece_quant {a : Modes J E L} (ha : RapidModes a) (h : ℝ) (x : F J L) :
    piece j (quant θ h a x) = quant (soloθ j θ) h (solo j a) (piece j x) := by
  suffices he : (piece j).comp (quant θ h a) =
      (quant (soloθ j θ) h (solo j a)).comp (piece j) from
    DFunLike.congr_fun he x
  apply ext_basis_to
  intro i n
  have hs := rapid_solo j ha
  have h₁ := (((ha.quant_summable θ h).hasSum.mapL
    (ContinuousLinearMap.apply ℂ _ (e i n))).mapL (piece j)).tsum_eq
  have h₂ := ((hs.quant_summable (soloθ j θ) h).hasSum.mapL
    (ContinuousLinearMap.apply ℂ _ (piece j (e i n)))).tsum_eq
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  unfold quant
  simp only [ContinuousLinearMap.apply_apply] at h₁ h₂
  rw [← h₁,← h₂]
  refine tsum_congr fun k => ?_
  rw [wave_apply θ h k ((ha.good k).bound.imp fun _ h => h.2),map_smul,piece_e,piece_e]
  split
  · subst i
    rw [wave_apply _ h k ((hs.good k).bound.imp fun _ h => h.2)]
    rfl
  · simp

theorem piece_expand {p : ℕ → Modes J E L} (hp : ∀ i, RapidModes (p i))
    (K : ℕ) (h : ℝ) (x : F J L) :
    piece j (expand θ K p h x) =
      expand (soloθ j θ) K (fun i => solo j (p i)) h (piece j x) := by
  simp only [expand,sum_apply,smul_apply,map_sum,
    RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece_quant j θ (hp i)]

end RapidModes
end BerryTabor.Toroidal
