module

public import BerryTabor.ConcentrationClassicalLaw

@[expose] public section


/-!
# Ellipticity of positive real order

Two-sided growth outside a ball implies bounded sublevels and a global
moderate weight of the kind used by the relative operator calculus.
The order may be any positive real number.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point)
open SmoothLower (Weight)

variable {d : ℕ} {m : ℝ} {H : Batch.FunctionSpace d}

def growthRate (m : ℝ) (x : Point d) := (1+‖x‖)^m

def Elliptic (H : Batch.FunctionSpace d) (m : ℝ) :=
  0 < m ∧ ∃ L D R : ℝ, 0 < L ∧ 0 < D ∧ ∀ x : Point d, R ≤ ‖x‖ →
    L * growthRate m x ≤ H.val x ∧ H.val x ≤ D * growthRate m x

theorem growthRate_one (hm : 0 < m) (x : Point d) : 1 ≤ growthRate m x :=
  Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hm.le

theorem growthRate_add (hm : 0 < m) (x y : Point d) :
    growthRate m (x+y) ≤ growthRate m x * growthRate m y := by
  unfold growthRate
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [norm_add_le x y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]) hm.le

theorem growthRate_continuous (d : ℕ) (m : ℝ) :
    Continuous (growthRate (d := d) m) :=
  ((continuous_const (y := (1:ℝ))).add continuous_norm).rpow_const fun x =>
    Or.inl (show 1+‖x‖ ≠ (0:ℝ) by positivity)

namespace Elliptic

theorem global (he : Elliptic H m) :
    ∃ c L D : ℝ, 0 < L ∧ 0 < D ∧ ∀ x : Point d, 1 ≤ H.val x + c ∧
      L * growthRate m x ≤ H.val x + c ∧ H.val x+c ≤ D * growthRate m x := by
  obtain ⟨hm,L,D,R,hL,hD,ha⟩ := he
  have hc : Continuous (fun x => (H.val x, L * growthRate m x)) :=
    H.smooth.continuous.prodMk (continuous_const.mul (growthRate_continuous d m))
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Point d) R).exists_bound_of_continuousOn
    hc.continuousOn
  let c := 1 + 2 * |K|
  have hp : 0 < c := by dsimp only [c]; positivity
  refine ⟨c,L,D+c+|K|,hL,by positivity,fun x => ?_⟩
  have hx := growthRate_one hm x
  have hn : 0 ≤ L * growthRate m x := mul_nonneg hL.le (zero_le_one.trans hx)
  rcases le_total R ‖x‖ with hr | hr
  · obtain ⟨hu,hv⟩ := ha x hr
    refine ⟨?_,?_,?_⟩
    · dsimp only [c]; linarith [abs_nonneg K]
    · linarith
    · nlinarith [abs_nonneg K]
  have hh := hK x (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
  have h₁ : |H.val x| ≤ |K| := by
    exact (norm_fst_le (H.val x,L * growthRate m x)).trans (hh.trans (le_abs_self K))
  have h₂ : L * growthRate m x ≤ |K| :=
    (le_abs_self _).trans ((norm_snd_le (H.val x,L * growthRate m x)).trans
      (hh.trans (le_abs_self K)))
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  refine ⟨?_,?_,?_⟩
  · dsimp only [c]; linarith
  · dsimp only [c]; linarith
  · nlinarith [abs_nonneg K]

theorem sublevels (he : Elliptic H m) (t : ℝ) :
    Bornology.IsBounded (H.val ⁻¹' Iic t) := by
  obtain ⟨hm,L,D,R,hL,_,ha⟩ := he
  obtain ⟨S,hS⟩ := (tendsto_atTop_atTop.mp (tendsto_rpow_atTop hm)) ((t+1)/L)
  refine (Metric.isBounded_closedBall (x := (0 : Point d)) (r := max R S)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  change H.val x ≤ t at hx
  by_contra! h
  have ht := (ha x ((le_max_left _ _).trans h.le)).1
  have hu : t+1 ≤ L * growthRate m x := by
    rw [mul_comm]
    exact (div_le_iff₀ hL).mp (hS (1+‖x‖) (by linarith [le_max_right R S]))
  linarith

theorem weight (he : Elliptic H m) :
    ∃ W : Weight H, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Space d,
      growthRate m (coord d x) ≤ B * W.f x := by
  obtain ⟨c,L,D,hL,hD,ha⟩ := he.global
  obtain ⟨K,hK⟩ := exists_nat_gt m
  have hb (x : Point d) : growthRate m x ≤ L⁻¹ * (H.val x+c) :=
    (le_inv_mul_iff₀ hL).mpr (ha x).2.1
  refine ⟨⟨c,fun x => (ha x).1,⟨K,D*L⁻¹,by positivity,?_⟩⟩,L⁻¹,by positivity,
    fun x => hb _⟩
  intro x y
  have hh : growthRate m y ≤ (1+‖y‖)^K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) hK.le
  have hp : 0 ≤ growthRate m y := zero_le_one.trans (growthRate_one he.1 _)
  have hc : 0 ≤ H.val x+c := zero_le_one.trans (ha x).1
  calc H.val (x+y)+c ≤ D * growthRate m (x+y) := (ha _).2.2
       _ ≤ D * (growthRate m x * growthRate m y) :=
           mul_le_mul_of_nonneg_left (growthRate_add he.1 x y) hD.le
       _ ≤ D * (L⁻¹ * (H.val x+c) * (1+‖y‖)^K) := by
           exact mul_le_mul_of_nonneg_left (mul_le_mul (hb x) hh hp (by positivity)) hD.le
       _ = _ := by ring

end Elliptic
end BerryTabor.Toroidal.Angular
