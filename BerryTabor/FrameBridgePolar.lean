module

public import BerryTabor.FrameBridge
public import BerryTabor.RarePolarResidual
public import BerryTabor.RarePolarDifferences

@[expose] public section


/-!
# The angular trace criterion in the polar calculus

The finite diagonal condition concerns action modes before any correction.
The number of powers in the polynomial exceeds the desired operator order
by d to allow for summation over all active modes. The energy expansion
then recovers the shorter power needed by the polar argument.
-/
open Set Filter Topology MeasureTheory

noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)
open ContinuousLinearMap (adjoint)

local instance frameBridgePolarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance frameBridgePolarProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

section Powers
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : Map F Y} {Q : Family (Operators Y)} {K n : ℕ}

omit [CompleteSpace Y] in
theorem shorten_power (hq : Remainder 0 Q)
    (hu : small K (post (Q ^ K) (post (1-Q) T)))
    (hn : small K (post (Q ^ (K+n)) T)) :
    small K (post (Q ^ K) T) := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    rw [← Nat.add_assoc] at hn
    have hu' := small.post_bounded (bounded_power hq n) hu
    have he : post (Q ^ (K+n)) T =
        post (Q ^ (K+n+1)) T + post (Q ^ n) (post (Q ^ K) (post (1-Q) T)) := by
      have hh : post (Q ^ n) (post (Q ^ K) (post (1-Q) T)) =
          post (Q ^ (K+n)) (post (1-Q) T) := by
        rw [Nat.add_comm K n,pow_add]
        rfl
      rw [hh,pow_succ]
      funext h
      apply ContinuousLinearMap.ext
      intro x
      change _ = (Q^(K+n)) h (Q h (T h x)) + (Q^(K+n)) h (T h x - Q h (T h x))
      rw [← map_add,add_sub_cancel]
      rfl
    obtain ⟨a,ha,ha'⟩ := hn
    obtain ⟨b,hb,hb'⟩ := hu'
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    rw [he]
    filter_upwards [ha',hb'] with h hx hy
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hx hy)

end Powers

variable {d K : ℕ} {D : Set (Space d)} {θ : Offset d} {p q : Series d}
    {A L : Map (Angular.Physical d) Y}

/-- One scalar inequality per active mode on each compact subcollar. -/
def DiagonalTest (K : ℕ) (D : Set (Space d)) (θ : Offset d)
    (A L : Map (Angular.Physical d) Y) : Prop :=
  ∀ S ⊆ D, IsCompact S → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ z : Label d, actionPoint θ h z ∈ S →
      FrameBridge.diagonal (K+d) (pair A A h) (pair A L h) (pair L L h)
        (mFourierLp 2 z) ≤ C*h^(d+(K+K))

namespace DiagonalTest

theorem trace (ht : DiagonalTest K D θ A L) (b : RapidModes.TestCut D) :
    FrameBridge.TraceTest mFourierBasis (K+d) K (pair A A) (pair A L) (pair L L)
      (actionOperator θ b) := by
  obtain ⟨C,hC,hc⟩ := ht _ b.inside b.compact
  obtain ⟨B,hb⟩ := b.compact.exists_bound_of_continuous b.smooth.continuous
  obtain ⟨R,Λ,hR,hr⟩ := difference_count b.compact (isCompact_singleton (x := 0)) θ 0
  have he : integerAction d (0 : Label d) = 0 :=
    add_left_cancel (a := integerAction d 0)
      (by rw [← integerAction_add,add_zero,add_zero])
  refine FrameBridge.TraceTest.of_finite (d := d) (Λ := Λ) (C := B^2 * C) (by positivity) hR ?_
  filter_upwards [hr,hc,self_mem_nhdsWithin] with h hh hc (hp : 0 < h)
  have hz (z : Label d) (hm : actionPoint θ h z ∈ tsupport b.χ) : z ∈ Λ h :=
    hh.2 0 z (by rwa [zero_add]) (by simp [actionPoint, he])
  refine ⟨hh.1,fun i hi => ?_,fun i => ?_⟩
  · rw [coe_mFourierBasis, action_character]
    have hn := image_eq_zero_of_notMem_tsupport (mt (hz i) hi)
    change (↑(b.χ (actionPoint θ h i)) : ℂ) • _ = _
    rw [hn,Complex.ofReal_zero,zero_smul]
  rw [coe_mFourierBasis, action_character]
  by_cases hm : actionPoint θ h i ∈ tsupport b.χ
  · have hh' := hc i hm
    simp only [pair,FrameBridge.diagonal_eq] at hh' ⊢
    rw [map_smul,map_smul,norm_smul,Complex.norm_real,mul_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2) hh' (sq_nonneg _) (sq_nonneg _)
  · have hn := image_eq_zero_of_notMem_tsupport hm
    unfold actionPoint at hn
    rw [hn,Complex.ofReal_zero,zero_smul]
    simp only [FrameBridge.diagonal,map_zero,inner_zero_right,sub_zero]
    positivity

theorem long_power (ht : DiagonalTest K D θ A L) (b : RapidModes.TestCut D) :
    small K (post (defect A ^ (K+d)) (after L (actionOperator θ b))) := by
  have h := FrameBridge.power_bound (A := A) (L := L) (ht.trace b)
  simp only [small,post,after,Pi.pow_apply]
  exact h

theorem lifted_energy (ha : small 0 A)
    (hg : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (he : RapidModes.Represents θ K (pair (fourier A) (fourier L)) q)
    (b : RapidModes.TestCut D) :
    small K (post (defect A ^ K) (post (1 - defect A) (after L (actionOperator θ b)))) := by
  have hv : post (1 - defect A) (after L (actionOperator θ b)) =
      after A (pullFamily (torusUnitary d) (pair (fourier A) (fourier L) * b.A θ)) := by
    have hw : 1 - defect A = fun h => (A h).comp (adjoint (A h)) := sub_sub_cancel 1 _
    rw [hw]
    funext h
    apply ContinuousLinearMap.ext
    intro x
    let u := torusUnitary d
    change A h (adjoint (A h) (L h (u.symm (b.A θ h (u x))))) =
      A h (u.symm (adjoint (through u A h) (L h (u.symm (b.A θ h (u x))))))
    rw [adjoint_through,u.symm_apply_apply]
  rw [hv]
  exact lifted_power ha hg (fun x hx => hu x (b.inside hx))
    (he.mul (cut_rep θ K b)) ((cut_support K b).mul q K)

/-- No space of graph amplitudes, reverse parametrix or tests on arbitrary
graph maps are inputs. -/
theorem elliptic (ht : DiagonalTest K D θ A L) (ha : small 0 A) (hl : small 0 L)
    (hg : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (he : RapidModes.Represents θ K (pair (fourier A) (fourier L)) q)
    (b : RapidModes.TestCut D) :
    Elliptic K (fourier A) (fourier L) (b.A θ) :=
  Elliptic.transfer (torusUnitary d) (elliptic_of_powers K ha hl (cut_power ha hg hu b)
    (shorten_power (bounded_defect ha) (lifted_energy ha hg hu he b) (ht.long_power b)))

end DiagonalTest
end BerryTabor.Polar
