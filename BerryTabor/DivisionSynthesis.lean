module

public import BerryTabor.DivisionShift

@[expose] public section


/-! # Exact localized input vectors for a compact angular factor -/
noncomputable section
namespace BerryTabor.PhaseShift
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal
open RapidModes (TestCut)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {D : Set (Space d)} {φ : E × Space d → ℝ} {a : Arg E d → ℂ}
    {ψ : Space d → ℂ} {θ : Offset d} {h : ℝ} {n : lattice d}

def weight (b : Polar.Factor D) (ψ : Space d → ℂ) (θ : Offset d) (h : ℝ)
    (n k : lattice d) := ψ (h • (k:Space d)) * b.harmonics () (mid θ h k () n) k

def active (b : Polar.Factor D) (θ : Offset d) (h : ℝ) (n : lattice d) : Finset (lattice d) :=
  if hh : 0 < h then (finite_column b θ hh n).choose else ∅

theorem active_spec (b : Polar.Factor D) (θ : Offset d) (hh : 0 < h) (n : lattice d) :
    ∀ k ∉ active b θ h n, b.harmonics () (mid θ h k () n) k = 0 := by
  rw [active,dite_eq_left hh]
  exact (finite_column b θ hh n).choose_spec

def input (b : Polar.Factor D) (ψ : Space d → ℂ) (θ : Offset d) (h : ℝ) (n : lattice d) :
    State d :=
  ∑ k ∈ active b θ h n, weight b ψ θ h n k • e () (n+k)

theorem input_bound (b : Polar.Factor D) (θ : Offset d) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h n, ‖input b ψ θ h n‖ ≤ B := by
  obtain ⟨B,hB,hb,hr⟩ := b.rapid.dominated 0 0
  obtain ⟨C,hC,hc⟩ := derivative_bound hψ hk 0
  refine ⟨C * ∑' k, B k,mul_nonneg hC (tsum_nonneg hb),fun h n => ?_⟩
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB.sum_le_tsum (active b θ h n)
    (fun k _ => hb k)) hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul,e_norm,mul_one,weight,norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) hC
  · simpa using hc 0 le_rfl (h • (k:Space d))
  · simpa [mode] using hr k () (mid θ h k () n)

theorem input_fixed (b : Polar.Factor D) (c : TestCut D)
    (hχ : ∀ v ∈ tsupport ψ, c.χ (point θ h n + v) = 1) :
    c.A θ h (input b ψ θ h n) = input b ψ θ h n := by
  rw [input,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : h • (k:Space d) ∈ tsupport ψ
  · have hh := hχ _ hk
    rw [← point_add,point] at hh
    rw [map_smul,c.on_mode,hh,Complex.ofReal_one,one_smul]
  simp [weight,image_eq_zero_of_notMem_tsupport hk]

theorem cutShift_kernel (hφ : ContDiff ℝ ∞ φ) (a : Arg E d → ℂ) (b : Polar.Factor D)
    (ψ : Space d → ℂ) (θ : Offset d) (hh : 0 < h) (n : lattice d) (x : E) :
    kernel φ (cutShift φ a b ψ) h (point θ h n) x =
      ∑ k ∈ active b θ h n, weight b ψ θ h n k * kernel φ a h (point θ h (n+k)) x := by
  rw [kernel,cutShift,← tsum_mul_left,tsum_eq_sum (s := active b θ h n)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm,column_term hφ a b hh θ n k x,weight,mul_assoc]
  intro k hk
  rw [mul_left_comm,column_term hφ a b hh θ n k x,active_spec b θ hh n _ hk,zero_mul,mul_zero]

end BerryTabor.PhaseShift
