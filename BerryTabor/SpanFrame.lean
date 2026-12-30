module

public import BerryTabor.FrameBridgeIntegral
public import BerryTabor.RarePolarLeading

@[expose] public section


/-!
# Pointwise spanning of single physical columns

At each action it suffices to approximate one family of columns. Neither
the approximants nor their constants have to be uniform in the action.
Only the Gram expansion and ordinary action cutoffs control propagation
of those approximants through powers of the defect.
-/

open Filter Topology MeasureTheory Set
noncomputable section
namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal
open RapidModes (TestCut)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d N m : ℕ} {D : Set (Space d)} {θ : Offset d}
    {A L : Map (State d) Y} {p q s : Series d}

def SampleSpan (m : ℕ) (D : Set (Space d)) (θ : Offset d) (A L : Map (State d) Y) : Prop :=
  ∀ x ∈ D, ∃ n : ℝ → lattice d, Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
    ∃ (b : TestCut D) (v : ℝ → State d) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ‖v h‖ ≤ C ∧
        ‖L h (e () (n h)) - A h (b.A θ h (v h))‖ ≤ C*h^m

theorem finite_cut_power (ha : small 0 A)
    (hp : RapidModes.Represents θ N (pair A A) p) (hu : UnitOn p D)
    (hm : m ≤ N) (b : TestCut D) :
    small m (post (defect A ^ m) (after A (b.A θ))) := by
  obtain ⟨r,hr,_,ht⟩ := local_step (n := 0) hp (cut_rep θ N b)
    (fun x hx => hu x (b.inside hx)) (cut_support N b) (fun _ _ h => by omega) m
  have he : Remainder m (expand θ N r) := by
    rw [expand_sum]
    refine Remainder.sum _ fun i hi => ?_
    by_cases h : i < m
    · rw [ht i (Finset.mem_range.mp hi) (by omega)]
      refine ⟨0,le_rfl,Eventually.of_forall fun h => ?_⟩
      simp [liftPower,quant_zero]
    exact (lift_order _ (RapidModes.quant_bound θ (hr.nice i))).weaken (by omega)
  have hh := (hr.error.weaken hm).add he
  rw [sub_add_cancel] at hh
  rw [defect_after]
  exact ha.after_bounded hh

theorem SampleSpan.defect_bound (h : SampleSpan m D θ A L) (ha : small 0 A)
    (hp : RapidModes.Represents θ N (pair A A) p) (hu : UnitOn p D)
    (hm : m ≤ N) {x : Space d} (hx : x ∈ D) :
    ∃ n : ℝ → lattice d, Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        ‖(FrameBridge.gap (A h)^m) (L h (e () (n h)))‖ ≤ B*h^m := by
  obtain ⟨n,hn,b,v,C,hC,hc⟩ := h x hx
  obtain ⟨R,hR,hr⟩ := finite_cut_power ha hp hu hm b
  obtain ⟨M,hM,hw⟩ := bounded_power (bounded_defect ha) m
  refine ⟨n,hn,M*C+R*C,by positivity,?_⟩
  filter_upwards [hr,hw,hc,self_mem_nhdsWithin] with t hr hw hh (ht : 0 < t)
  rw [pow_zero,mul_one] at hw
  let G := (defect A ^ m) t
  let u := L t (e () (n t))
  let w := A t (b.A θ t (v t))
  change ‖G u‖ ≤ _
  rw [add_mul]
  apply (norm_le_norm_sub_add _ (G w)).trans
  rw [← map_sub]
  refine add_le_add (((G.le_opNorm _).trans
    (mul_le_mul hw hh.2 (norm_nonneg _) hM)).trans_eq (mul_assoc _ _ _).symm) ?_
  have hi := ((post (defect A ^ m) (after A (b.A θ)) t).le_opNorm (v t)).trans
    (mul_le_mul hr hh.1 (norm_nonneg _) (by positivity))
  exact hi.trans_eq (by ring)

namespace DiagonalTest
open ContinuousLinearMap (adjoint)
theorem schur_square (A L : Map (State d) Y) (m : ℕ) (h : ℝ) (x : State d) :
    inner ℂ x (schurOp m (pair A A) (pair A L) (pair L L) h x) =
      ((‖(FrameBridge.gap (A h) ^ m) (L h x)‖^2 : ℝ) : ℂ) := by
  have ha : adjoint (FrameBridge.gap (A h) ^ m) = FrameBridge.gap (A h) ^ m :=
    (FrameBridge.gap_self _).pow m
  rw [schurOp,Pi.sub_apply,Pi.mul_apply,Pi.star_apply,sub_apply,inner_sub_right,
    mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  erw [Complex.ofReal_pow,← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((FrameBridge.gap (A h)^m) (L h x))]
  conv_rhs =>
    rw [← ContinuousLinearMap.adjoint_inner_right,ha,← mul_apply_eq_comp,← pow_add,
      FrameBridge.gap_pow,inner_sub_right,← ContinuousLinearMap.adjoint_inner_left (A h)]
  simp only [pair,inverseProduct,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

end DiagonalTest
end BerryTabor.Polar
