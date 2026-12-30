module

public import BerryTabor.MatchingWaveBoundedTail
public import BerryTabor.MatchingWaveBandStable

@[expose] public section


/-!
# Uniform propagation in action space

Retaining the angular modes with displacement at most one makes the
coupling strictly local on the action lattice. Its columns over a ball
of radius m only sample actions up to radius m + 1/2.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification
open scoped Classical

variable {d : ℕ} (θ : Offset d) {h : ℝ} (hh : h ≠ 0) {R : ℝ}

theorem finite_ball (hh : h ≠ 0) (R : ℝ) :
    {i | ‖location θ h i‖ ≤ R}.Finite :=
  finite_location θ (f := fun x => ‖x‖) (fun t => by
    refine (Metric.isBounded_closedBall (x := (0 : Point d)) (r := t)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx) hh R

def balls (hh : h ≠ 0) (R : ℝ) (n : ℕ) : Finset (Index d) :=
  (finite_ball θ hh (R+n)).toFinset

theorem mem_balls (hh : h ≠ 0) (R : ℝ) (n : ℕ) (i : Index d) :
    i ∈ balls θ hh R n ↔ ‖location θ h i‖ ≤ R+n := (finite_ball θ hh _).mem_toFinset

theorem coord_small (x : Space d) : ‖coord d x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le x i

theorem location_move (z k : lattice d) :
    ‖location θ h ((),z+k)‖ ≤ ‖location θ h ((),z)‖ + |h| * ‖k‖ := by
  have he : location θ h ((),z+k) =
      location θ h ((),z) + coord d (h • (k:Space d)) := by
    unfold location
    rw [← map_add]
    simp only [Submodule.coe_add]
    congr 1
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((coord_small _).trans ?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact le_rfl

theorem mask_one {z k : lattice d} {m : ℕ}
    (hz : ‖location θ h ((),z)‖ ≤ m) (hk : |h| *‖k‖ ≤ 1) :
    lift (χ m) () (mid θ h k () z) = 1 := by
  apply (χ m).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,mid,map_add]
  refine (norm_add_le _ _).trans (add_le_add hz ((coord_small _).trans ?_))
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |h| / 2 * ‖k‖ ≤ 1/2
  linarith

theorem short_propagates {a : ℕ → Modes Unit (Space d) (lattice d)}
    (ha : ∀ i, Controlled (a i)) (hh : h ≠ 0) (R : ℝ) (n : ℕ) :
    Propagates (basis Unit (lattice d)) (balls θ hh R n) (balls θ hh R (n+1))
      (∑ i ∈ Finset.Ico 1 (order d), h^i • short θ h (a i)) := by
  rintro ⟨⟨⟩,z⟩ hz ⟨⟨⟩,w⟩ hw
  rw [mem_balls] at hz hw
  let k := w-z
  have he : z+k = w := add_sub_cancel _ _
  have hn : ¬ |h| * ‖k‖ ≤ 1 := by
    intro hk
    have hu := location_move θ (h := h) z k
    rw [he] at hu
    push_cast at hw
    linarith
  rw [sum_apply,inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change inner ℂ (e () w) ((h^i • short θ h (a i)) (e () z)) = 0
  rw [← he,smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    short,((ha i).retain h).entry θ h]
  rw [retain,ite_eq_right hn,mul_zero]

namespace BoundedLower

variable (A : BoundedLower d) {m : ℕ}

theorem short_agree {z : lattice d} (hz : ‖location θ h ((),z)‖ ≤ m) (i : ℕ) :
    short θ h ((A.cut m).a i) (e () z) = short θ h (A.a i) (e () z) := by
  apply Matching.coeff_ext (basis Unit (lattice d))
  rintro ⟨⟨⟩,w⟩
  let k := w-z
  have he : z+k = w := add_sub_cancel _ _
  change inner ℂ (e () w) _ = inner ℂ (e () w) _
  rw [← he,short,short,(((A.cut m).nice i).controlled.retain h).entry θ h,
    ((A.controlled i).retain h).entry θ h,retain,retain]
  split_ifs with hk
  · change mask (lift (χ m)) (A.a i) () (mid θ h k () z) k = _
    rw [mask,mask_one θ hz hk,one_smul]
  rfl

theorem shortCoupling_agree {z : Index d} (hz : ‖location θ h z‖ ≤ m) :
    (A.cut m).shortCoupling θ h (basis Unit (lattice d) z) =
      A.shortCoupling θ h (basis Unit (lattice d) z) := by
  rcases z with ⟨⟨⟩,z⟩
  rw [Lower.shortCoupling,shortCoupling,sum_apply,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,smul_apply]
  exact congrArg (h^i • ·) (A.short_agree θ hz i)

end BoundedLower
end BerryTabor.Toroidal.RapidModes
