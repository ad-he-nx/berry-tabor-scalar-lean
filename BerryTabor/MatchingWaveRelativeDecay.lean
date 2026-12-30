module

public import BerryTabor.MatchingWaveRelativeSpectral
public import BerryTabor.MatchingWaveBand

@[expose] public section


/-!
# Weighted localization of low-energy states under relative perturbations

We estimate the norm of the shifted diagonal applied to a low-energy
vector outside consecutive action balls. This gives bounds on entire
spectral subspaces, uniformly in the number of levels in the band.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set Filter Topology
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis κ ℂ H) {q : κ → ℝ} {M c : ℝ} {B S : H →L[ℂ] H}

theorem tail_weighted (s : Finset κ)
    (hM : 0 ≤ M) (ho : ∀ i ∉ s, M ≤ q i + c) (x : (multiplier b q).domain) :
    M * ‖tailOp b s (x : H)‖ ≤ ‖tailOp b s (weighted b q c x)‖ := by
  apply (sq_le_sq₀ (mul_nonneg hM (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  refine hasSum_le ?_ ((parseval b (tailOp b s (x : H))).mul_left (M ^ 2))
    (parseval b (tailOp b s (weighted b q c x)))
  intro i
  rw [tail_coeff,tail_coeff,weighted_coeff]
  split_ifs with hi
  · simp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hM (abs_nonneg _)).mpr
    ((ho i hi).trans (le_abs_self _))) (sq_nonneg _)

variable [CompleteSpace H] (D : DiscreteBasis (relativeSum b q c B))

def GraphBound (s : Finset κ) (M a : ℝ) : Prop :=
  ∀ x : (relativeSum b q c B).domain, D.Low M (x : H) →
    ‖tailOp b s (weighted b q c x)‖ ≤ a * ‖(x:H)‖

theorem low_shift (hs : IsSelfAdjoint (relativeSum b q c B))
    (hM : 1 ≤ M) (hc : |c| ≤ M)
    (x : (relativeSum b q c B).domain) (hx : D.Low M (x : H)) :
    D.Low M (weighted b q c x + B (weighted b q c x)) ∧
      ‖weighted b q c x + B (weighted b q c x)‖ ≤ 2*M*‖(x:H)‖ := by
  obtain ⟨hl,hn⟩ := D.low_apply hs (zero_le_one.trans hM) x hx
  rw [← relative_shift]
  constructor
  · intro i hi
    rw [inner_add_right,inner_smul_right,hl i hi,hx i hi,mul_zero,zero_add]
  refine (norm_add_le _ _).trans ((add_le_add hn ?_).trans
    (le_of_eq (show M*‖(x:H)‖ + M*‖(x:H)‖ = 2*M*‖(x:H)‖ by ring)))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem low_weight (hs : IsSelfAdjoint (relativeSum b q c B))
    (hM : 1 ≤ M) (hc : |c| ≤ M) (hb : ‖B‖ ≤ 1/2)
    (x : (relativeSum b q c B).domain) (hx : D.Low M (x : H)) :
    ‖weighted b q c x‖ ≤ 4*M*‖(x:H)‖ := by
  have hn := (low_shift b D hs hM hc x hx).2
  let z := weighted b q c x
  have hu : ‖B z‖ ≤ 1/2*‖z‖ := (B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hl := norm_sub_le (z+B z) (B z)
  rw [add_sub_cancel_right] at hl
  change ‖z + B z‖ ≤ _ at hn
  change ‖z‖ ≤ _
  linarith

theorem relative_recurrence {s t : Finset κ} (hs : IsSelfAdjoint (relativeSum b q c B))
    (hM : 1 ≤ M) (hc : |c| ≤ M) (hb : ‖B‖ ≤ 1/2)
    (ho : ∀ i ∉ t, 4*M ≤ q i+c) (hp : Propagates b s t S)
    {u δ a r : ℝ} (hu : ‖S‖ ≤ u) (hδ : ‖B-S‖ ≤ δ)
    (hr : 0 ≤ r) (ha : GraphBound b D s M a) (ht : GraphBound b D t M r) :
    GraphBound b D t M (r/2 + u*a + 4*M*δ) := by
  intro x hx
  have hM' := zero_lt_one.trans_le hM
  let z := weighted b q c x
  let y := z+B z
  have hy : D.Low M y := (low_shift b D hs hM hc x hx).1
  have hn : ‖y‖ ≤ 2*M*‖(x:H)‖ := (low_shift b D hs hM hc x hx).2
  have hz : ‖z‖ ≤ 4*M*‖(x:H)‖ := low_weight b D hs hM hc hb x hx
  have h₁ : ‖tailOp b t y‖ ≤ r/2*‖(x:H)‖ := by
    let v : (relativeSum b q c B).domain := ⟨y,D.low_dom hy⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*M)
    calc
      _ ≤ ‖tailOp b t (weighted b q c v)‖ := tail_weighted b t (by positivity) ho v
      _ ≤ r*(2*M*‖(x:H)‖) := (ht v hy).trans (mul_le_mul_of_nonneg_left hn hr)
      _ = _ := by ring
  have h₂ : ‖tailOp b t (S z)‖ ≤ u * (a * ‖(x:H)‖) :=
    (tail_bound b s t hp z).trans (mul_le_mul hu (ha _ hx) (norm_nonneg _)
      ((norm_nonneg _).trans hu))
  have h₃ : ‖tailOp b t ((B-S) z)‖ ≤ δ * (4*M*‖(x:H)‖) :=
    (tail_norm b t _).trans (((B-S).le_opNorm _).trans
      (mul_le_mul hδ hz (norm_nonneg _) ((norm_nonneg _).trans hδ)))
  have he : z = y - S z - (B-S) z := by
    change z = z + B z - S z - (B z - S z)
    abel
  change ‖tailOp b t z‖ ≤ _
  rw [he,map_sub,map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans (le_of_eq (by ring)))

end BerryTabor.Toroidal
