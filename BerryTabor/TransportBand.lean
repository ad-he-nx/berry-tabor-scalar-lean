module

public import BerryTabor.TransportAction
public import BerryTabor.UniformJet

@[expose] public section


/-! # Finite angular bandwidth of the physical matrix tests -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions PhaseShift Polar
open scoped ContDiff
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n : ℕ} {X M J : Type} [MeasurableSpace M] {μ : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition μ J d X} {P : ℝ → Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ}
    {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)}

def Limited (θ : Offset d) (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)) :=
  ∃ K : Set (E d), IsCompact K ∧ ∀ h : ℝ, 0 < h → ∀ z : Label d,
    actionPoint θ h z ∉ K → A h (mFourierLp 2 z) = 0

def tested (A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)) (h : ℝ) (z w : Label d) :=
  inner ℂ (A h (mFourierLp 2 (z+w))) (L h (mFourierLp 2 z))

theorem Limited.band (hA : Limited θ A) (hL : Limited θ L) : Banded (tested A L) := by
  obtain ⟨K,hK,ha⟩ := hA
  obtain ⟨T,hT,hl⟩ := hL
  obtain ⟨R,hR⟩ := (hK.union hT).isBounded.subset_closedBall 0
  have hr (x : E d) (hx : x ∈ K ∪ T) : ‖x‖ ≤ |R| :=
    (show ‖x‖ ≤ R by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hx).trans
      (le_abs_self _)
  refine ⟨|R| + |R|, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) z w hw
  unfold tested
  by_cases hx : actionPoint θ h (z+w) ∈ K
  · rw [hl h hh z ?_,inner_zero_right]
    intro hy
    have hu := (norm_sub_le _ _).trans
      (add_le_add (hr _ (Or.inl hx)) (hr _ (Or.inr hy)))
    change ‖PhaseShift.point θ h (integerAction d (z+w)) - PhaseShift.point θ h (integerAction d z)‖ ≤ _ at hu
    rw [integerAction_add,point_add,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le] at hu
    exact (not_lt_of_ge hu) hw
  rw [ha h hh _ hx,inner_zero_left]

theorem Limited.sum {f : Fin n → Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)}
    (hf : ∀ i, Limited θ (f i)) : Limited θ (∑ i, f i) := by
  choose K hk ha using hf
  refine ⟨⋃ i, K i,isCompact_iUnion hk,fun h hh z hz => ?_⟩
  simp only [Finset.sum_apply,sum_apply]
  exact Finset.sum_eq_zero fun i _ => ha i h hh z (fun he => hz (mem_iUnion.mpr ⟨i,he⟩))

open Toroidal.FourierLocal in
theorem Atom.limited (U : Atom B P D tube) (θ : Offset d) :
    Limited θ (U.first θ) ∧ Limited θ (U.second θ) := by
  let f (u : Input d) := u.2.2.2
  have hk : IsCompact (f '' tsupport U.C.a) := U.C.compact.image (by unfold f; fun_prop)
  have hz (h : ℝ) (z : Label d) (hv : actionPoint θ h z ∉ f '' tsupport U.C.a) :
      U.raw θ h (integerAction d z) = 0 := by
    let I := actionPoint θ h z
    have he (x η : E d) : U.C.a (h,x,η,I) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy => hv ⟨_,hy,rfl⟩)
    have hzero : rawVector U.G.smooth U.C.smooth U.C.compact U.t h I = 0 := by
      apply Lp.ext
      filter_upwards [(state_mem U.G.smooth U.C.smooth U.C.compact U.t h I).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume : Measure (E d))] with x hx hx'
      rw [rawVector,hx,hx']
      simp [state,Left.wave,he]
    change U.U.insert (columnScale d U.t h • rawVector U.G.smooth U.C.smooth U.C.compact U.t h I) = 0
    rw [hzero,smul_zero,map_zero]
  constructor
  · refine ⟨_,hk,fun h hh z hv => ?_⟩
    rw [first,ContinuousLinearMap.comp_apply,Window.Column.A,operator_column _ _ _ _ _ hh]
    exact hz h z hv
  · refine ⟨_,hk,fun h hh z hv => ?_⟩
    rw [← Polar.fourier_apply,second,synth_apply (U.finite_output θ hh),output,hz h z hv,Atom.value_zero]

end BerryTabor.Canonical.Transport
