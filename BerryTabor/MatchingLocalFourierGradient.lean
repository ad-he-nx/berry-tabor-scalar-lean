module

public import BerryTabor.MatchingLocalFourierSymbol

@[expose] public section


/-!
# Shift estimates from ordinary symbol derivatives

The degree of polynomial growth is arbitrary. A derivative bounded by
a temperate positive order function suffices for all commutators.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label site)
open IntegralActions (lattice coord)
open scoped ContDiff Classical

variable {d : ℕ} {p g : Point d → ℝ}

structure Temperate (p : Point d → ℝ) : Prop where
  pos : ∀ ξ, 0 < p ξ
  growth : ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ ξ η, p η ≤ B * (1+‖η-ξ‖)^N * p ξ

def Gradient (p g : Point d → ℝ) :=
  Differentiable ℝ g ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C * p x

def coordBound (d : ℕ) := ‖(coord d).toContinuousLinearMap‖

theorem latticeStep (h : ℝ) (hh : 0 < h) (k n : Label d) :
    ‖latticePoint h (n+k) - latticePoint h n‖ ≤ h * coordBound d * freq k := by
  let l := (Angular.frequencies d).symm k
  have he : latticePoint h (n+k) - latticePoint h n = h • coord d l := by
    funext j
    have hu : label l = k := (Angular.frequencies d).apply_symm_apply k
    simp only [latticePoint,site,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,
      Pi.smul_apply,smul_eq_mul,Int.cast_add,label_coord,hu]
    ring
  rw [he,norm_smul,Real.norm_of_nonneg hh.le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  exact ((coord d).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem Temperate.vector_shift_all (hp : Temperate p) :
    ∃ (N : ℕ), ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {C : ℝ}, 0 ≤ C → ∃ (D : ℝ), 0 ≤ D ∧ ∀ g : Point d → G, Differentiable ℝ g →
      (∀ ξ, ‖fderiv ℝ g ξ‖ ≤ C * p ξ) → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k n,
        ‖g (latticePoint h (n+k)) - g (latticePoint h n)‖ ≤
          h * D * freq k ^ N * p (latticePoint h n) := by
  obtain ⟨B,N,hB,hN⟩ := hp.growth
  let L := coordBound d
  have hL : 0 ≤ L := norm_nonneg _
  refine ⟨N+1,?_⟩
  intro G _ _ C hC
  refine ⟨C * B * (1+L)^N * L,by positivity,?_⟩
  intro g hd hb h hh hh' k n
  let x := latticePoint h n
  let y := latticePoint h (n+k)
  let r := ‖y-x‖
  have hr : r ≤ h * L * freq k := latticeStep h hh k n
  have hf : 0 ≤ freq k := zero_le_one.trans (freq_ge k)
  have ht : 1 + r ≤ (1+L) * freq k := by
    have hu : h * L ≤ L := mul_le_of_le_one_left hL hh'
    linarith [mul_le_mul_of_nonneg_right hu hf,freq_ge k]
  have hu (z) (hz : z ∈ Metric.closedBall x r) :
      ‖fderiv ℝ g z‖ ≤ C * (B * (1+r)^N * p x) := by
    have hv := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hv
    refine (hb z).trans (mul_le_mul_of_nonneg_left ((hN x z).trans ?_) hC)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hv _) _) hB) (hp.pos _).le
  have he := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hu (Metric.mem_closedBall_self (norm_nonneg _)) (show y ∈ Metric.closedBall x r from
      Metric.mem_closedBall.mpr (dist_eq_norm _ _).le)
  refine he.trans ?_
  have hp' := hp.pos x
  have hn : 0 ≤ r := norm_nonneg _
  calc
    _ ≤ C * (B * ((1+L) * freq k)^N * p x) * (h * L * freq k) := by gcongr
    _ = _ := by change _ = _ * p x; rw [mul_pow,pow_succ]; ring

theorem Temperate.vector_shift {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : Temperate p) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g : Point d → G, Differentiable ℝ g →
      (∀ ξ, ‖fderiv ℝ g ξ‖ ≤ C * p ξ) → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k n,
        ‖g (latticePoint h (n+k)) - g (latticePoint h n)‖ ≤
          h * D * freq k ^ N * p (latticePoint h n) := by
  obtain ⟨N,hn⟩ := hp.vector_shift_all
  exact ⟨N,hn hC⟩

theorem Gradient.shift (hg : Gradient p g) (hp : Temperate p) : ShiftBound p g := by
  obtain ⟨hd,C,hC,hb⟩ := hg
  obtain ⟨N,D,hD,hu⟩ := hp.vector_shift (G := ℝ) hC
  refine ⟨N,D,hD,fun h hh hl k n => ?_⟩
  simpa only [Real.norm_eq_abs] using hu g hd hb h hh hl k n

end BerryTabor.Toroidal.FourierLocal
