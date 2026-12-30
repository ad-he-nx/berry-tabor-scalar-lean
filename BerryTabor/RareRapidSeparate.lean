module

public import BerryTabor.RareRapidChange

@[expose] public section


/-!
# Single-chart estimates and interactions between distinct charts

The local intertwiner is fixed on a compact patch. Tests on different
cutoffs may use different constants. On disjoint supports in that patch
the mixed estimate follows from microlocal unitarity alone.
-/

open Filter Topology
open scoped Classical

noncomputable section

namespace BerryTabor.Symbol

variable {J : Type} [Fintype J] {d : ℕ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {P : ℝ → Y →ₗ.[ℂ] Y} {Q A S T : Family (Operators G)}
    {U : Family (G →L[ℂ] Y)}

def MapEstimate (d : ℕ) (P : ℝ → Y →ₗ.[ℂ] Y)
    (Q A : Family (Operators G)) (U : Family (G →L[ℂ] Y)) : Prop :=
  ∃ B R Z : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ 0 ≤ Z ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ D : OperatorMap (P h) (Q h) (A h) B (R*h^(order d)) (Z*h^(d+1)), D.U = U h

def Overlap (U V : Family (G →L[ℂ] Y)) (S T : Family (Operators G)) : Family (Operators G) :=
  fun h => (ContinuousLinearMap.adjoint ((U h).comp (S h))).comp ((V h).comp (T h))

theorem MapEstimate.gram (ht : MapEstimate d P Q A U) :
    Remainder (d+1) ((fun h => (ContinuousLinearMap.adjoint (A h)).comp (A h)) -
      Overlap U U A A) := by
  obtain ⟨_,_,Z,_,_,hZ,hh⟩ := ht
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hh] with h hd
  obtain ⟨D,he⟩ := hd
  rw [Pi.sub_apply,Overlap,← he]
  exact D.gram

theorem MapEstimate.separate (ht : MapEstimate d P Q A U)
    (hs : Remainder 0 S) (ht' : Remainder 0 T)
    (h₁ : ∀ h, (A h).comp (S h) = S h) (h₂ : ∀ h, (A h).comp (T h) = T h)
    (hz : ∀ h, (ContinuousLinearMap.adjoint (S h)).comp (T h) = 0) :
    Remainder (d+1) (Overlap U U S T) := by
  have he : star S * ((fun h => (ContinuousLinearMap.adjoint (A h)).comp (A h)) -
      Overlap U U A A) * T = -Overlap U U S T := by
    funext h
    have e₁ (x) : A h (S h x) = S h x := DFunLike.congr_fun (h₁ h) _
    have e₂ (x) : A h (T h x) = T h x := DFunLike.congr_fun (h₂ h) _
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    have hxy : inner ℂ (T h x) (S h y) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.comp_apply,hz]
      simp
    change inner ℂ ((ContinuousLinearMap.adjoint (S h))
      (((ContinuousLinearMap.adjoint (A h)).comp (A h) - Overlap U U A A h) (T h x))) y = _
    simp only [Overlap,ContinuousLinearMap.adjoint_inner_left,sub_apply,
      ContinuousLinearMap.comp_apply,inner_sub_left,e₁,e₂,hxy,zero_sub,Pi.neg_apply,
      neg_apply,inner_neg_left]
  have hr := (hs.star.mul ht.gram).mul ht'
  rw [he,Nat.zero_add,Nat.add_zero] at hr
  simpa only [neg_neg] using hr.neg

namespace OperatorMap

variable {P₀ : Y →ₗ.[ℂ] Y} {Q₀ A₀ : Operators G} {b r z b' r' z' : ℝ}

def enlarge (D : OperatorMap P₀ Q₀ A₀ b r z)
    (hb : b ≤ b') (hr : r ≤ r') (hz : z ≤ z') : OperatorMap P₀ Q₀ A₀ b' r' z' where
  U := D.U
  L := D.L
  bound := D.bound.trans hb
  range := D.range
  action := D.action
  gram := D.gram.trans hz
  egorov := D.egorov.trans hr

end OperatorMap

private theorem uniform_overlaps {U : J → Family (G →L[ℂ] Y)} {a : J → Family (Operators G)}
    (h : ∀ i j, i ≠ j → Remainder (d+1) (Overlap (U i) (U j) (a i) (a j))) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      ‖Overlap (U i) (U j) (a i) (a j) h‖ ≤ c*h^(d+1) := by
  let s := {ij : J × J // ij.1 ≠ ij.2}
  let v (k : s) := Overlap (U k.val.1) (U k.val.2) (a k.val.1) (a k.val.2)
  obtain ⟨c,hc,he⟩ := Remainder.uniform (a := v)
    (fun k => h k.val.1 k.val.2 k.property)
  exact ⟨c,hc,he.mono fun _ hh i j hij => hh ⟨(i,j),hij⟩⟩

theorem LocalOperators.of_charts {U : J → Family (G →L[ℂ] Y)}
    {q a : J → Family (Operators G)}
    (ht : ∀ i, MapEstimate d P (q i) (a i) (U i))
    (cross : ∀ i j, i ≠ j → Remainder (d+1) (Overlap (U i) (U j) (a i) (a j))) :
    LocalOperators d P q a := by
  choose B R Z hB hR hZ hh using ht
  obtain ⟨c,hc,h⟩ := uniform_overlaps cross
  refine ⟨∑ i, B i, ∑ i, R i, (∑ i, Z i) + c,
    Finset.sum_nonneg fun i _ => hB i,add_nonneg (Finset.sum_nonneg fun i _ => hZ i) hc,?_⟩
  filter_upwards [eventually_all.mpr hh,h,self_mem_nhdsWithin] with t he hx (hp : 0 < t)
  choose D hD using he
  have le (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) (i : J) : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ _)
  have he' (i : J) : Z i ≤ (∑ i, Z i) + c := (le _ hZ i).trans (le_add_of_nonneg_right hc)
  refine ⟨fun i => (D i).enlarge (le _ hB i)
    (mul_le_mul_of_nonneg_right (le _ hR i) (by positivity))
    (mul_le_mul_of_nonneg_right (he' i) (by positivity)),?_⟩
  intro i j hij
  simp only [OperatorMap.enlarge,hD]
  exact (hx i j hij).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hZ i)) (by positivity))

end BerryTabor.Symbol
