module

public import BerryTabor.RarePolarPhysical

@[expose] public section


/-!
# Leading Gram behavior on individual characters

For each action in the open collar choose an approaching outgoing
frequency. A cutoff equal to one there localizes the leading Gram
estimate. No global condition on the leading coefficient is needed.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular
open RapidModes (TestCut)

variable {d K : ℕ} {D : Set (Space d)} {p : Series d} {θ : Offset d}
    {Q : Family (Operator d)}

theorem positive_order (hk : 0 < K) (hp : RapidModes.Represents θ K Q p) (h0 : p 0 = 0) :
    Remainder 1 Q := by
  have he : Remainder 1 (expand θ K p) := by
    rw [expand_sum]
    refine Remainder.sum _ fun i _ => ?_
    cases i with
    | zero =>
      rw [h0]
      refine ⟨0,le_rfl,Eventually.of_forall fun h => ?_⟩
      simp [liftPower,quant_zero]
    | succ i =>
      exact (lift_order _ (RapidModes.quant_bound θ (hp.nice (i+1)))).weaken (by omega)
  have hh := (hp.error.weaken hk).add he
  rwa [sub_add_cancel] at hh

theorem leading_cut (hk : 0 < K) (hp : RapidModes.Represents θ K Q p) (hu : UnitOn p D)
    (a : TestCut D) : Remainder 1 ((1-Q)*a.A θ) := by
  have ha := cut_rep θ K a
  have hu' : UnitOn p (tsupport a.χ) := fun x hx => hu x (a.inside hx)
  have hh := Through.raise hu' (cut_support K a) (K := K) (n := 0) (fun _ _ h => by omega)
  rw [sub_mul,one_mul]
  exact positive_order hk (rep_sub ha (hp.mul ha)) (hh 0 hk (by omega))

def moving (θ : Offset d) (x : Space d) : ℝ → lattice d :=
  (mid_tendsto θ (0 : lattice d) () x).choose

theorem moving_limit (θ : Offset d) (x : Space d) :
    Tendsto (fun h => h • ((moving θ x h : Space d) + θ h ())) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have hh := (mid_tendsto θ (0 : lattice d) () x).choose_spec
  simpa only [mid,Submodule.coe_zero,smul_zero,add_zero,moving] using hh

theorem leading_column (hk : 0 < K) (hp : RapidModes.Represents θ K Q p) (hu : UnitOn p D)
    (ho : IsOpen D) {x : Space d} (hx : x ∈ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖e () (moving θ x h) - Q h (e () (moving θ x h))‖ ≤ B*h := by
  obtain ⟨ψ,hψ,hc,hin,hn⟩ := RapidModes.smooth_smaller (isCompact_singleton (x := x))
    (U := D) (fun y hy => ho.mem_nhds (by simpa only [mem_singleton_iff.mp hy] using hx))
  let a : TestCut D := ⟨ψ,hψ,hc,hin⟩
  have hh := (moving_limit θ x).eventually (hn x (mem_singleton _))
  obtain ⟨B,hB,hb⟩ := leading_cut hk hp hu a
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,hb] with h hh hb
  have he : a.A θ h (e () (moving θ x h)) = e () (moving θ x h) := by
    change a.χ (h • ((moving θ x h : Space d)+θ h ())) = 1 at hh
    rw [a.on_mode,hh,Complex.ofReal_one,one_smul]
  have hr := application hb (e () (moving θ x h))
  rw [e_norm,mul_one,pow_one,Pi.mul_apply,mul_apply_eq_comp,he] at hr
  exact hr

end BerryTabor.Polar
