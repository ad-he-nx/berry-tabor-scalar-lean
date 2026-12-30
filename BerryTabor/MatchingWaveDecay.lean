module

public import BerryTabor.MatchingWaveHall

@[expose] public section


/-!
# Decay outside a low-energy action region

For a bounded coupling moving actions by at most one unit, a fixed
number of enlargements of a low sublevel set gives arbitrary powers
of the coupling norm on every low-energy vector.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set Filter Topology
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis κ ℂ H) (s t : Finset κ)
    {B : H →L[ℂ] H} {q : κ → ℝ} {M : ℝ}

def tailOp : H →ₗ[ℂ] H := LinearMap.id - windowLinear b s

theorem tail_coeff (x : H) (i : κ) :
    inner ℂ (b i) (tailOp b s x) = if i ∈ s then 0 else inner ℂ (b i) x := by
  change inner ℂ (b i) (x - window b s x) = _
  rw [inner_sub_right,window_coeff]
  split <;> simp

theorem tail_norm (x : H) : ‖tailOp b s x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine hasSum_le ?_ (parseval b (tailOp b s x)) (parseval b x)
  intro i
  rw [tail_coeff]
  split
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  exact le_rfl

def Propagates (B : H →L[ℂ] H) : Prop :=
  ∀ i ∈ s, ∀ j ∉ t, inner ℂ (b j) (B (b i)) = 0

theorem tail_bound (hp : Propagates b s t B) (x : H) :
    ‖tailOp b t (B x)‖ ≤ ‖B‖ * ‖tailOp b s x‖ := by
  have he : tailOp b t (B x) = tailOp b t (B (tailOp b s x)) := by
    apply coeff_ext b
    intro j
    rw [tail_coeff,tail_coeff]
    split_ifs with hj
    · rfl
    change _ = inner ℂ (b j) (B (x - window b s x))
    rw [map_sub,inner_sub_right,window,map_sum,inner_sum]
    have hz (i) (hi : i ∈ s) :
        inner ℂ (b j) (B (inner ℂ (b i) x • b i)) = 0 := by
      rw [map_smul,inner_smul_right,hp i hi j hj,mul_zero]
    rw [Finset.sum_eq_zero hz,sub_zero]
  rw [he]
  exact (tail_norm b t _).trans (B.le_opNorm _)

theorem tail_lower (hM : 0 ≤ M) (ho : ∀ i ∉ s, M ≤ q i)
    (x : (multiplier b q).domain) :
    M * ‖tailOp b s (x : H)‖ ≤ ‖tailOp b s (multiplier b q x)‖ := by
  apply (sq_le_sq₀ (mul_nonneg hM (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  refine hasSum_le ?_ ((parseval b (tailOp b s (x : H))).mul_left (M ^ 2))
    (parseval b (tailOp b s (multiplier b q x)))
  intro i
  rw [tail_coeff,tail_coeff,multiplier_coeff]
  split_ifs with hi
  · simp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hM (abs_nonneg _)).mpr
    ((ho i hi).trans (le_abs_self _))) (sq_nonneg _)

namespace DiscreteBasis

variable {P : H →ₗ.[ℂ] H} (D : DiscreteBasis P)

def Low (M : ℝ) (x : H) : Prop := ∀ i, M < |D.level i| → inner ℂ (D.basis i) x = 0

theorem low_dom {x : H} (hx : D.Low M x) : x ∈ P.domain := by
  let s := (D.finite_band (-M) M).toFinset
  have he : x = window D.basis s x := by
    apply coeff_ext D.basis
    intro i
    rw [window_coeff]
    split_ifs with hi
    · rfl
    exact hx i (lt_of_not_ge (fun h => hi
      ((D.finite_band (-M) M).mem_toFinset.mpr (abs_le.mp h))))
  rw [he]
  exact P.domain.sum_mem fun i _ => P.domain.smul_mem _ (D.dom i)

variable [CompleteSpace H]

theorem low_apply (hp : IsSelfAdjoint P) (hM : 0 ≤ M)
    (x : P.domain) (hx : D.Low M (x : H)) : D.Low M (P x) ∧ ‖P x‖ ≤ M * ‖(x : H)‖ := by
  constructor
  · intro i hi
    rw [D.coeff hp,hx i hi,mul_zero]
  let s := (D.finite_band (-M) M).toFinset
  have he (i) (hi : i ∈ s) : |0 - D.level i| ≤ M := by
    rw [zero_sub,abs_neg]
    exact abs_le.mpr ((D.finite_band (-M) M).mem_toFinset.mp hi)
  have ho (i) (hi : i ∉ s) : inner ℂ (D.basis i) (x : H) = 0 :=
    hx i (lt_of_not_ge (fun h => hi ((D.finite_band (-M) M).mem_toFinset.mpr (abs_le.mp h))))
  simpa using D.spectral_upper hp hM he x ho

end DiscreteBasis
end BerryTabor.Toroidal
