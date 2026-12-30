module

public import BerryTabor.RareRapidMap

@[expose] public section


/-!
# From a fixed cutoff comparison to Egorov estimates on every word

A cutoff D with value one on the selected frequencies yields the
cutoff 1 − (1 − D)^K. Both have the same plateau. The power K is
chosen so that the localization error has the required order.
-/

open Filter Topology
open scoped Classical

noncomputable section

namespace BerryTabor.Symbol

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {d : ℕ} {V : PhaseBand} {r : Profile} {G : ChartModel d V r}

def plateau (K : ℕ) (D : Family (Operators F)) : Family (Operators F) :=
  fun h => 1 - (1 - D h)^K

omit [CompleteSpace F] in
theorem plateau_bound {D : Family (Operators F)} (hd : Remainder 0 D) {K : ℕ} (hK : 0 < K) :
    Remainder 0 (plateau K D) := by
  obtain ⟨C,hC,hc⟩ := hd
  refine ⟨1 + (1+C)^K,by positivity,?_⟩
  filter_upwards [hc] with h hh
  rw [pow_zero,mul_one] at hh ⊢
  have he : ‖(1 : Operators F)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine (norm_sub_le _ _).trans (add_le_add he ((norm_pow_le' _ hK).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add he hh)) _

/-- Two operator estimates before any normal form. No comparison map
or error constant depends on a word. -/
def CutoffComparison (d : ℕ) (S : ℝ → SpectralBand) (Q A : Family (Operators F)) : Prop :=
  ∃ B R Z : ℝ, 0 ≤ B ∧ 0 ≤ Z ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    Nonempty (CutoffMap (S h) (Q h) (A h) B (R*h^(order d)) (Z*h^(d+1)))

namespace Model

variable (M : Model G F) (D : Family (Operators F)) {S : ℝ → SpectralBand}

theorem egorov_of_cutoff (hm : M.C.Multiplicative)
    (hb : ∀ Q ∈ M.C.ops, Remainder 0 Q)
    (ho : ∀ h, Orthonormal ℂ fun i : (G.grid h).Label => M.e h i 0)
    (hd : D ∈ M.C.ops)
    (he : ∀ h : ℝ, 0 < h → ∀ i, D h (M.e h i 0) = M.e h i 0)
    (hc : CutoffComparison d S M.P (plateau (order d) D)) : Egorov M S := by
  intro W hw
  have hK : 1 < order d := by unfold order; omega
  obtain ⟨B,R,Z,hB,hZ,hc'⟩ := hc
  obtain ⟨A,hA,hA'⟩ := plateau_bound (hb _ hd) (zero_lt_one.trans hK)
  obtain ⟨P,hP,hP'⟩ := hb _ M.op
  obtain ⟨C,hC,hC'⟩ := hw.localized hK hm hd (P := 1) (Or.inr rfl)
  obtain ⟨C₁,hC₁,hC₁'⟩ := hw.localized hK hm hd (Or.inl M.op)
  refine ⟨B*A,R+B*(P*C+C₁),C+A*C+Z,by positivity,by positivity,?_⟩
  filter_upwards [hc',hA',hP',hC',hC₁',self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with h ht ha hp hx hy hpos hsmall
  change 0 < h at hpos
  change h < 1 at hsmall
  rw [pow_zero,mul_one] at ha hp
  obtain ⟨T⟩ := ht
  let L := plateau (order d) D h
  let v (i : (G.grid h).Label) := W h (M.e h i 0)
  have hv (i) : ‖v i‖ = 1 := by
    rw [show v i = W h (M.e h i 0) from rfl,
      ContinuousLinearMap.norm_map_of_mem_unitary (hw.unit h)]
    exact (ho h).norm_eq_one _
  have hx' (i) : ‖v i - L (v i)‖ ≤ C*h^(order d) := by
    have H := hx _ (he h hpos i)
    simp only [Pi.one_apply,one_apply_eq_self,(ho h).norm_eq_one,mul_one] at H
    unfold L plateau
    rw [sub_apply,one_apply_eq_self,sub_sub_cancel]
    exact H
  have hy' (i) : ‖M.P h (v i) - L (M.P h (v i))‖ ≤ C₁*h^(order d) := by
    have H := hy _ (he h hpos i)
    rw [(ho h).norm_eq_one,mul_one] at H
    unfold L plateau
    rw [sub_apply,one_apply_eq_self,sub_sub_cancel]
    exact H
  refine ⟨{
    E := T.E
    P := T.P
    selfAdjoint := T.selfAdjoint
    basis := T.basis
    dom := T.dom
    eigen := T.eigen
    U := T.U.comp L
    bound := (T.U.opNorm_comp_le L).trans (mul_le_mul T.bound ha (norm_nonneg _) hB)
    range := fun i => T.range (v i)
    gram := ?_
    egorov := ?_ }⟩
  · intro i j
    have hgram := T.gram_error (hv i) (hv j) ha (hx' i) (hx' j)
    have hinner : inner ℂ (v i) (v j) = if i = j then 1 else 0 := by
      unfold v
      rw [ContinuousLinearMap.inner_map_map_of_mem_unitary (hw.unit h),
        orthonormal_iff_ite.mp (ho h)]
    rw [hinner] at hgram
    refine hgram.trans ?_
    have hle : h^(order d) ≤ h^(d+1) :=
      pow_le_pow_of_le_one hpos.le hsmall.le (by unfold order;omega)
    rw [add_mul,add_mul,mul_assoc A]
    gcongr
  · intro i
    exact (T.compare_error (hv i) hp (hx' i) (hy' i)).trans_eq (by ring)

end Model
end BerryTabor.Symbol
