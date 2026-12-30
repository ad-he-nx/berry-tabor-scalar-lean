module

public import BerryTabor.SamplingCoefficients

@[expose] public section


/-! # Recovering a full symbol jet from one family of nearby columns -/
noncomputable section
namespace BerryTabor.Sampling
open Set Filter Topology IntegralActions Toroidal
open scoped ContDiff
variable {d n : ℕ} {x : Space d} {f g : ℝ × Space d → ℂ}

open Symbol Polar
variable {θ : Offset d} {s : Series d} {Q : Family (Operator d)}

def Near (θ : Offset d) (x : Space d) (z : ℝ → lattice d) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ‖h • ((z h:Space d)+θ h ()) - x‖ ≤ D*h

def Tiny (θ : Offset d) (x : Space d) (n : ℕ) (Q : Family (Operator d)) : Prop :=
  ∀ z, Near θ x z → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ‖Q h (e () (z h))‖ ≤ B*h^n

theorem Near.shift {z : ℝ → lattice d} (hz : Near θ x z) (l : lattice d) :
    Near θ x (fun h => z h + l) := by
  obtain ⟨D,hD,hd⟩ := hz
  refine ⟨D+‖l‖,by positivity,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  rw [Submodule.coe_add,add_right_comm,smul_add,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hh le_rfl).trans_eq ?_)
  rw [norm_smul,Real.norm_of_nonneg hp.le,add_mul,mul_comm h]
  rfl

theorem site (θ : Offset d) (x : Space d) (k : lattice d) :
    ∃ z, Near θ x z ∧ ∃ r : ℝ → Space d, Bounded r ∧ ∀ h : ℝ, 0 < h → ∀ l : lattice d,
      x + h • (r h + (l:Space d)) = mid θ h k () (z h+l) := by
  obtain ⟨D,hD⟩ := mid_near (J := Unit) (lattice d)
  choose! z hz using fun h (hh : 0 < h) => hD hh θ 0 () x
  let r (h : ℝ) := h⁻¹ • (h • ((z h:Space d)+θ h ()) - x) + (1/2:ℝ) • (k:Space d)
  have he (h : ℝ) (hh : 0 < h) :
      ‖h • ((z h:Space d)+θ h ()) - x‖ ≤ h * |D| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self D) hh.le)
    simpa [mid] using hz h hh
  refine ⟨z,⟨|D|,abs_nonneg _,?_⟩,r,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [mul_comm]
    exact he h hh
  · refine ⟨Metric.closedBall 0 (|D| + ‖(1/2:ℝ) • (k:Space d)‖),isCompact_closedBall _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (he h hh) (by positivity)).trans_eq (inv_mul_cancel_left₀ hh.ne' _)
  · intro h hh l
    simp only [r,mid,Submodule.coe_add,smul_add,smul_inv_smul₀ hh.ne']
    module

theorem detects (hs : RapidModes.Represents θ n Q s) (ht : Tiny θ x n Q)
    (i : ℕ) (hi : i < n) (k : lattice d) : s i () x k = 0 := by
  obtain ⟨z,hz,r,hr,he⟩ := site θ x k
  refine coefficients (a := fun j y => s j () y k) (fun j => ((hs.nice j).good k).smooth ())
    hr ?_ i hi
  intro l
  obtain ⟨B,hB,hb⟩ := ht _ (hz.shift l)
  obtain ⟨C,hC,hc⟩ := hs.error
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc,self_mem_nhdsWithin] with h hh hc' (hp : 0 < h)
  rw [he h hp,← RapidModes.expand_entry θ h n hs.nice]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e_norm,one_mul,add_mul]
  let a := e () (z h+l)
  have hd := ((Q h - expand θ n s h).le_of_opNorm_le_of_le hc'
    (show ‖a‖ ≤ 1 from (e_norm _ _).le))
  rw [sub_apply,mul_one,norm_sub_rev] at hd
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hh hd)

end BerryTabor.Sampling
