module

public import BerryTabor.RarePolarTransfer
public import BerryTabor.RarePolarLocalization

@[expose] public section


/-!
# Lifting a leading amplitude by a right Weyl factor

The defect I − AA* acting on A times a localized torus operator
reduces to I − A*A on the torus. Thus the raw Gram expansion
controls the full power of the physical defect on each lift.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular
open ContinuousLinearMap (adjoint)

variable {F G Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {K : ℕ}

theorem defect_after (A : Map F Y) (U : Family (Operators F)) (K : ℕ) :
    post (defect A ^ K) (after A U) = after A ((1-pair A A)^K * U) := by
  induction K with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    funext h
    apply ContinuousLinearMap.ext
    intro x
    change defect A h (post (defect A ^ k) (after A U) h x) =
      A h (_ - _)
    rw [ih,map_sub]
    rfl

theorem defect_through (e : G ≃ₗᵢ[ℂ] F) (A : Map G Y) :
    defect (through e A) = defect A := by
  funext h
  apply ContinuousLinearMap.ext
  intro x
  change x - A h (e.symm (adjoint (through e A h) x)) = x - _
  rw [adjoint_through,e.symm_apply_apply]
  rfl

theorem through_defect (e : G ≃ₗᵢ[ℂ] F) (A : Map G Y)
    (U : Family (Operators F)) (K : ℕ) :
    through e (post (defect A ^ K) (after A (pullFamily e U))) =
      after (through e A) ((1-pair (through e A) (through e A))^K * U) := by
  rw [← defect_after,defect_through]
  funext h
  apply ContinuousLinearMap.ext
  intro x
  change (defect A ^ K) h (A h (pulled e (U h) (e.symm x))) =
    (defect A ^ K) h (A h (e.symm (U h x)))
  rw [pulled_symm]

omit [CompleteSpace F] [CompleteSpace Y] in
theorem small.after_bounded {A : Map F Y} {U : Family (Operators F)}
    (ha : small 0 A) (hu : Remainder K U) : small K (after A U) := by
  obtain ⟨C,hC,hc⟩ := ha.zero_bound
  obtain ⟨B,hB,hb⟩ := hu
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hc,hb] with h hc hb
  rw [mul_assoc]
  exact ((A h).opNorm_comp_le (U h)).trans (mul_le_mul hc hb (norm_nonneg _) hC)

omit [CompleteSpace G] [CompleteSpace F] [CompleteSpace Y] in
theorem small.through_bound (e : G ≃ₗᵢ[ℂ] F) {A : Map G Y}
    (ha : small K A) : small K (through e A) := by
  obtain ⟨C,hC,hc⟩ := ha
  exact ⟨C,hC,hc.mono fun h hh => (comp_identify_le e (A h)).trans hh⟩

variable {d : ℕ} {S : Set (Space d)} {p q : Series d} {θ : Offset d}
    {A : Map (Angular.Physical d) Y} {U : Family (Operator d)}

theorem lifted_power (ha : small 0 A)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p S)
    (hq : RapidModes.Represents θ K U q) (hs : Within q S) :
    small K (post (defect A ^ K) (after A (pullFamily (torusUnitary d) U))) := by
  apply small.of_through (torusUnitary d)
  rw [through_defect]
  exact small.after_bounded (ha.through_bound (torusUnitary d)) (local_power hp hq hu hs)

theorem cut_power (ha : small 0 A)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p S)
    (b : RapidModes.TestCut S) :
    small K (post (defect A ^ K) (after A (actionOperator θ b))) :=
  lifted_power ha hp (fun x hx => hu x (b.inside hx)) (cut_rep θ K b) (cut_support K b)

end BerryTabor.Polar
