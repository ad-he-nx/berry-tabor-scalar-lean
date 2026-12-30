module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Detecting the physical range by a forward trace test

Let G = A* A, E = A* L and S = L* L, where L is the image of the
angular quantizer A under the physical operator.  The diagonal of

    S - E* (∑ i < 2K, (1-G)^i) E

is a sum of squares. Control of its trace on one action cutoff suffices
for the high-order physical range estimate. The trace uses only the
three forward compressions. It is an extra test: their leading symbols
alone do not imply the required decay.
-/
noncomputable section
namespace BerryTabor.FrameBridge

open Filter Topology
open ContinuousLinearMap (adjoint)

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

abbrev Op (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] := F →L[ℂ] F

def gap (A : F →L[ℂ] Y) : Op Y := 1 - A.comp (adjoint A)

def invSum (n : ℕ) (G : Op F) : Op F := ∑ i ∈ Finset.range n, (1-G)^i

def diagonal (K : ℕ) (G E S : Op F) (x : F) : ℝ :=
  RCLike.re (inner ℂ x (S x) - inner ℂ (E x) (invSum (K+K) G (E x)))

theorem gap_self (A : F →L[ℂ] Y) : IsSelfAdjoint (gap A) := by
  rw [gap,IsSelfAdjoint,star_sub,star_one, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem gap_pow (A : F →L[ℂ] Y) (n : ℕ) (v : Y) :
    (gap A ^ n) v = v - A (invSum n ((adjoint A).comp A) (adjoint A v)) := by
  induction n generalizing v with
  | zero => simp [invSum]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,ih]
    have eq : adjoint A (gap A v) = ((1 : Op F) - (adjoint A).comp A) (adjoint A v) := by
      simp [gap]
    rw [eq, gap, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, sub_sub, ← map_add]
    congr 2
    rw [invSum,invSum,Finset.sum_range_succ',add_apply,
      pow_zero,one_apply_eq_self,add_comm]
    simp only [sum_apply,pow_succ,mul_apply_eq_comp]

theorem diagonal_eq (K : ℕ) (A L : F →L[ℂ] Y) (x : F) :
    diagonal K ((adjoint A).comp A) ((adjoint A).comp L) ((adjoint L).comp L) x =
      ‖(gap A ^ K) (L x)‖^2 := by
  have ha : adjoint (gap A ^ K) = gap A ^ K := (gap_self A).pow K
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ha, ← mul_apply_eq_comp, ← pow_add, gap_pow, inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_left A, diagonal]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace F] [CompleteSpace Y] in
/-- A bound on all finite diagonal sums gives an operator norm bound.
No countability assumption on the Hilbert basis is used. -/
theorem norm_of_finite {ι : Type*} (e : HilbertBasis ι ℂ F)
    (T : F →L[ℂ] Y) {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ s : Finset ι, ∑ i ∈ s, ‖T (e i)‖^2 ≤ C^2) :
    ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hc fun x => ?_
  have hlim := (e.hasSum_repr x).mapL T
  apply le_of_tendsto hlim.norm
  refine Eventually.of_forall fun s => ?_
  apply (norm_sum_le _ _).trans
  simp only [map_smul,norm_smul,HilbertBasis.repr_apply_apply]
  rw [mul_comm C]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans
    (mul_le_mul (e.orthonormal.sum_inner_products_le x) (ht s)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-- The order required on the trace is twice the desired operator order K.
The number N of powers of the defect may be larger than K to absorb
the loss from counting active columns.
Here B need not be self-adjoint or diagonal. -/
def TraceTest {ι : Type*} (e : HilbertBasis ι ℂ F) (N K : ℕ)
    (G E S B : ℝ → Op F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s : Finset ι,
    ∑ i ∈ s, diagonal N (G h) (E h) (S h) (B h (e i)) ≤ C*h^(K+K)

omit [CompleteSpace F] in
/-- Passing from uniformly small diagonal entries to the trace estimate
uses the number of active labels only. No off-diagonal estimate enters. -/
theorem TraceTest.of_finite {ι : Type*} {e : HilbertBasis ι ℂ F} {N K d : ℕ}
    {G E S B : ℝ → Op F} {Λ : ℝ → Finset ι} {C R : ℝ}
    (hc : 0 ≤ C) (hr : 0 ≤ R)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * ((Λ h).card : ℝ) ≤ R ∧
       (∀ i ∉ Λ h, B h (e i) = 0) ∧
       ∀ i, diagonal N (G h) (E h) (S h) (B h (e i)) ≤ C*h^(d+(K+K))) :
    TraceTest e N K G E S B := by
  classical
  refine ⟨R*C, by positivity, ?_⟩
  filter_upwards [ht,self_mem_nhdsWithin] with h hh (hp : 0 < h) s
  rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ Λ h) (fun i _ hi => by
    by_contra hn
    simp [hh.2.1 i hn,diagonal] at hi)]
  apply (Finset.sum_le_sum (fun i _ => hh.2.2 i)).trans
  rw [Finset.sum_const,nsmul_eq_mul,pow_add h d]
  calc
    _ ≤ ((Λ h).card : ℝ) * (C * (h^d * h^(K+K))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2))
    _ = h^d * ((Λ h).card : ℝ) * C * h^(K+K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.1 hc) (by positivity)

theorem power_bound {ι : Type*} {e : HilbertBasis ι ℂ F} {N K : ℕ}
    {A L : ℝ → F →L[ℂ] Y} {B : ℝ → Op F}
    (ht : TraceTest e N K (fun h => (adjoint (A h)).comp (A h))
      (fun h => (adjoint (A h)).comp (L h))
      (fun h => (adjoint (L h)).comp (L h)) B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖(gap (A h)^N).comp ((L h).comp (B h))‖ ≤ C*h^K := by
  obtain ⟨C,hC,hh⟩ := ht
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, ?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  refine norm_of_finite e _ (by positivity) fun s => ?_
  simp only [ContinuousLinearMap.comp_apply, ← diagonal_eq, mul_pow, Real.sq_sqrt hC,
    sq (h ^ K), ← pow_add]
  exact hh s

end BerryTabor.FrameBridge
