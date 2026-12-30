module

public import BerryTabor.DivisionLocal

@[expose] public section


/-! # Exact cancellation for a finite collection of inserted sheared phases -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Stationary MeasureTheory Filter Set Topology IntegralActions Toroidal Symbol
open scoped ContDiff

variable {d n : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

structure Charts (d n : ℕ) (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] where
  q : Fin n → E d × E d → E d
  p : Fin n → E d × E d → E d
  r : Fin n → E d × E d
  t : Fin n → ℝ
  G : ∀ i, Patch (q i) (p i) (r i) (t i)
  W : ∀ i, Window (G i)
  insert : Fin n → PhysicalSpace d →L[ℂ] Y

namespace Charts
variable (R : Charts d n Y)

abbrev Data := ∀ i, (R.W i).Column

def packet (a : R.Data) (h : ℝ) (I : E d) : Y :=
  ∑ i, R.insert i ((a i).normalizedVector h I)

def represents (a : R.Data) (θ : Offset d) (A : Polar.Map (State d) Y) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ k : lattice d, A h (e () k) = R.packet a h (PhaseShift.point θ h k)

variable {I : ℝ → E d} {x : E d} {f : E d → ℂ}

theorem packet_bounded (a : R.Data) (hi : Tendsto I (𝓝[>] 0) (𝓝 x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖R.packet a h (I h)‖ ≤ B := by
  let b := fun i => Real.sqrt ‖(a i).pairingLimit (a i) x‖ + 1
  have hb (i) : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(a i).normalizedVector h (I h)‖ ≤ b i := by
    have hu := Real.continuous_sqrt.continuousAt.tendsto.comp ((a i).limit (a i) hi).norm
    simp only [Function.comp_def,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      Real.sqrt_sq (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at hu
    exact (hu.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h
  refine ⟨∑ i, ‖R.insert i‖ * b i,Finset.sum_nonneg fun i _ => by unfold b; positivity,?_⟩
  filter_upwards [eventually_all.mpr hb] with h hh
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    ((R.insert i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh i) (norm_nonneg _)))

theorem cancel (a c : R.Data) (hf : ContDiff ℝ ∞ f)
    (ht : ∀ᶠ I in 𝓝 x, ∀ i y, (c i).onGraph I y = f I * (a i).onGraph I y) :
    ∃ b : R.Data, ∀ᶠ J in 𝓝 x, ∀ h : ℝ, 0 < h →
      R.packet c h J - f J • R.packet a h J = h • R.packet b h J := by
  choose b hb using fun i => Window.Column.subtract_divide_at hf
    (C := c i) (D := a i) (ht.mono fun _ he => he i)
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr hb] with J hJ h hh
  rw [packet,packet,packet,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← map_smul,← map_sub,hJ i h hh,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem vanish (a : R.Data)
    (ht : ∀ᶠ I in 𝓝 x, ∀ i y, (a i).onGraph I y = 0) :
    ∃ b : R.Data, ∀ᶠ J in 𝓝 x, ∀ h : ℝ, 0 < h →
      R.packet a h J = h • R.packet b h J := by
  choose b hb using fun i => Window.Column.divide_at
    (C := a i) (ht.mono fun _ he => he i)
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr hb] with J hJ h hh
  rw [packet,packet,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hJ i h hh,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]

end Charts
end BerryTabor.Canonical.Division
