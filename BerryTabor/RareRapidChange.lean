module

public import BerryTabor.RareRapidMerge

@[expose] public section


/-!
# Changing the model under a smaller cutoff

A local estimate for Q and A gives the same order of estimate for Q'
and A' provided AA' = A', A' is uniformly bounded, and (Q−Q') A'
has the required norm remainder. The original intertwiner is unchanged.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Symbol

variable {J : Type} [Fintype J]
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace OperatorMap

variable {P : Y →ₗ.[ℂ] Y} {Q Q' A A' : Operators G}
    {B R Z c r : ℝ} (D : OperatorMap P Q A B R Z)
    (ha : A.comp A' = A') (hc : ‖A'‖ ≤ c) (hr : ‖(Q-Q').comp A'‖ ≤ r)

theorem sandwich {S T D : Operators G} (hS : ‖S‖ ≤ c) (hT : ‖T‖ ≤ c) (hD : ‖D‖ ≤ Z) :
    ‖(ContinuousLinearMap.adjoint S).comp (D.comp T)‖ ≤ c * (Z*c) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul hS ((D.opNorm_comp_le T).trans
    (mul_le_mul hD hT (norm_nonneg _) ((norm_nonneg _).trans hD)))
    (norm_nonneg _) ((norm_nonneg _).trans hS)

include ha hc in
theorem gram_smaller :
    ‖(ContinuousLinearMap.adjoint A').comp A' -
      (ContinuousLinearMap.adjoint (D.U.comp A')).comp (D.U.comp A')‖ ≤ c * (Z*c) := by
  have he (x) : A (A' x) = A' x := DFunLike.congr_fun ha _
  refine (le_of_eq (congrArg norm ?_)).trans (sandwich hc hc D.gram)
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply,sub_apply,inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left,he]

include ha hc hr in
theorem egorov_smaller :
    ‖D.L.comp A' - D.U.comp (Q'.comp A')‖ ≤ R*c + B*r := by
  have he (x) : A (A' x) = A' x := DFunLike.congr_fun ha _
  have hid : D.L.comp A' - D.U.comp (Q'.comp A') =
      (D.L - D.U.comp (Q.comp A)).comp A' + D.U.comp ((Q-Q').comp A') := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub,he]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul D.egorov hc (norm_nonneg _) ((norm_nonneg _).trans D.egorov))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul D.bound hr (norm_nonneg _) ((norm_nonneg _).trans D.bound))

def smaller (ha : A.comp A' = A') (hc : ‖A'‖ ≤ c) (hr : ‖(Q-Q').comp A'‖ ≤ r) :
    OperatorMap P Q' A' B (R*c + B*r) (c * (Z*c)) where
  U := D.U
  L := D.L.comp A'
  bound := D.bound
  range x := by
    have he : A (A' x) = A' x := DFunLike.congr_fun ha _
    exact he ▸ D.range (A' x)
  action x := by
    have he : A (A' x) = A' x := DFunLike.congr_fun ha _
    refine Eq.trans ?_ (D.action (A' x))
    exact congrArg P.toFun (Subtype.ext (congrArg D.U he.symm))
  gram := gram_smaller D ha hc
  egorov := egorov_smaller D ha hc hr

theorem cross_smaller {F F' : Operators G} {U V : G →L[ℂ] Y}
    (ha : A.comp A' = A') (hf : F.comp F' = F') (hc : ‖A'‖ ≤ c) (hd : ‖F'‖ ≤ c)
    (h : ‖(ContinuousLinearMap.adjoint (U.comp A)).comp (V.comp F)‖ ≤ Z) :
    ‖(ContinuousLinearMap.adjoint (U.comp A')).comp (V.comp F')‖ ≤ c * (Z*c) := by
  have he (x) : A (A' x) = A' x := DFunLike.congr_fun ha _
  have hk (x) : F (F' x) = F' x := DFunLike.congr_fun hf _
  refine (le_of_eq (congrArg norm ?_)).trans (sandwich hc hd h)
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,he,hk]

end OperatorMap

omit [CompleteSpace G] in
theorem Remainder.uniform {K : ℕ} {a : J → Family (Operators G)}
    (h : ∀ i, Remainder K (a i)) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ‖a i h‖ ≤ c * h^K := by
  choose C hC hh using h
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩
  filter_upwards [eventually_all.mpr hh,self_mem_nhdsWithin] with h ht (hp : 0 < h)
  intro i
  exact (ht i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (by positivity))

theorem LocalOperators.smaller {d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y}
    {q a q' a' : J → Family (Operators G)}
    (ht : LocalOperators d P q a)
    (he : ∀ i h, (a i h).comp (a' i h) = a' i h)
    (hc : ∀ i, Remainder 0 (a' i))
    (hr : ∀ i, Remainder (order d) ((q i - q' i) * a' i)) :
    LocalOperators d P q' a' := by
  obtain ⟨B,R,Z,hB,hZ,hh⟩ := ht
  obtain ⟨c,hc₀,hc⟩ := Remainder.uniform hc
  obtain ⟨r,_,hr⟩ := Remainder.uniform (a := fun i => (q i - q' i) * a' i) hr
  refine ⟨B,R*c+B*r,c*(Z*c),hB,by positivity,?_⟩
  filter_upwards [hh,hc,hr] with h ht hb hq
  obtain ⟨D,hcross⟩ := ht
  simp only [pow_zero,mul_one] at hb
  rw [show (R*c + B*r)*h^(order d) = (R*h^(order d))*c + B*(r*h^(order d)) by ring,
    show c*(Z*c)*h^(d+1) = c*((Z*h^(d+1))*c) by ring]
  refine ⟨fun i => (D i).smaller (he i h) (hb i) (hq i),?_⟩
  exact fun i j hij => OperatorMap.cross_smaller (he i h) (he j h) (hb i) (hb j) (hcross i j hij)

end BerryTabor.Symbol
