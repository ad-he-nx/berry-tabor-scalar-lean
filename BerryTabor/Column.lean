module

public import BerryTabor.Normal
public import BerryTabor.ChartModel

@[expose] public section


/-! # The Weyl column and the corrected scalar levels -/
noncomputable section
namespace BerryTabor.Symbol
open Filter Set Topology
open scoped Classical

variable {J E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [NormedRing A] [NormedAlgebra ℝ A] {K : ℕ}
    (C : Calculus A (Modes J E L) K)

def energy (Q : Family A) (h : ℝ) (j : J) (x : E) :=
  ∑ i ∈ Finset.range K, h^i * (C.c i Q j x 0).re

def column (Q : Family A) (h : ℝ) (j : J) (x : E) (k : L) : ℂ :=
  if (k : E) = 0 then 0 else
    ∑ i ∈ Finset.range K, (h : ℂ)^i * C.c i Q j (x + (h/2) • (k:E)) k

omit [InnerProductSpace ℝ E] in
lemma energy_zero {Q : Family A} {H : J → E → ℝ} (hK : 0 < K)
    (hp : C.c 0 Q = principal H L) (j : J) (x : E) :
    energy C Q 0 j x = H j x := by
  rw [energy,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hK)]
  · simp [hp,principal]
  intro i _ hi
  simp [zero_pow hi]

omit [InnerProductSpace ℝ E] in
lemma energy_formula {Q : Family A} {H : J → E → ℝ} (hK : 0 < K)
    (hp : C.c 0 Q = principal H L) (h : ℝ) (j : J) (x : E) :
    energy C Q h j x = H j x + ∑ i ∈ Finset.Ico 1 K, h^i * (C.c i Q j x 0).re := by
  rw [energy, ← Finset.sum_range_add_sum_Ico _ (show 1 ≤ K by omega)]
  simp [hp,principal]

/-- Symbol bound on a compactly cut-off model. -/
def Rapid (C : Calculus A (Modes J E L) K) : Prop :=
  ∀ Q ∈ C.ops, ∀ n : ℕ, ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
    ∀ i < K, ∀ j x (k : L), ‖C.c i Q j x k‖ * ‖k‖ ^ n ≤ B i

variable {C} {Q : Family A} {ω : J → E → E} {δ : ℝ} {τ : ℕ}

lemma Localized.support (hl : Localized C ω δ τ (K-1) Q)
    (h : ℝ) (j : J) (x : E) (k : L) (hn : column C Q h j x k ≠ 0) :
    (k : E) ≠ 0 ∧
    |inner ℝ (k:E) (ω j (x + (h/2) • (k:E)))| * ‖k‖ ^ τ ≤ 2*δ := by
  unfold column at hn
  split_ifs at hn with hk
  · contradiction
  refine ⟨hk, le_of_not_gt fun he => hn (Finset.sum_eq_zero fun i hi => ?_)⟩
  rw [hl i (by have := Finset.mem_range.mp hi; omega) _ _ _ he,mul_zero]


theorem Rapid.bound (hr : Rapid C) (hq : Q ∈ C.ops) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ j x (k : L),
      ‖column C Q h j x k‖ * ‖k‖ ^ n ≤ B := by
  obtain ⟨B,hB,hb⟩ := hr Q hq n
  have hn := Finset.sum_nonneg (s := Finset.range K) fun i _ => hB i
  refine ⟨_,hn,?_⟩
  intro h hh hh' j x k
  unfold column
  split_ifs
  · simpa only [norm_zero,zero_mul] using hn
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  apply le_trans _ (hb i (Finset.mem_range.mp hi) j (x + (h/2) • (k:E)) k)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hh.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hh')

end BerryTabor.Symbol

namespace BerryTabor.ChartModel
variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)

/-- Replace only the higher symbol coefficients. -/
def corrected (Y : ℝ → G.J → G.E → ℝ) (hY : Y 0 = G.H 0) : ChartModel d V r where
  E := G.E
  dim := G.dim
  L := G.L
  vol := G.vol
  J := G.J
  D := G.D
  M := G.M
  C := G.C
  hD := G.hD
  hM := G.hM
  hC := G.hC
  charts := G.charts
  θ := G.θ
  H := Y
  interior := by rw [hY]; exact G.interior
  projection := by rw [hY]; exact G.projection
  contained := by rw [hY]; exact G.contained

lemma threshold_corrected (Y : ℝ → G.J → G.E → ℝ) (hY : Y 0 = G.H 0)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    (G.corrected Y hY).threshold hd hε = G.threshold hd hε := rfl

end BerryTabor.ChartModel
