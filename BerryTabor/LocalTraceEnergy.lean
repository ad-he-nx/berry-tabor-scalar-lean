module

public import BerryTabor.LocalTraceProportion
public import BerryTabor.LeadingSample

@[expose] public section


/-!
# Leading energy law for packets obtained by compact pseudodifferential cutoffs

Only equality of the principal symbols on the original critical support
is used. The remainder of the local product can be of any positive order.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Atom
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions PhaseShift Polar
open scoped ContDiff
open Rare.Box (Label)

local instance energyMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance energyProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition m J d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (T : Atom B P D tube) (r : ProductRule T.U P N)
    {θ : Offset d} {x : E d} {c₀ : ℝ} {z : ℝ → Label d}

def OnLeaf (x : E d) (c₀ : ℝ) : Prop :=
  ∀ y, (y,x) ∈ T.G.D → T.C.a (0,T.q (T.G.z (y,x)),y,x) ≠ 0 →
    r.b (0,T.q (T.G.z (y,x)),T.p (T.G.z (y,x))) =
      (c₀ : ℂ) * r.a (0,T.q (T.G.z (y,x)),T.p (T.G.z (y,x)))

theorem trace_relation (he : T.OnLeaf r x c₀) (y : E d) :
    (T.resultColumn r).onGraph x y = (c₀ : ℂ) * (T.input r).onGraph x y := by
  rw [Window.Column.image_graph (T.output_image r),Window.Column.image_graph (T.input_image r)]
  by_cases hv : T.C.onGraph x y = 0
  · rw [hv,mul_zero,mul_zero,mul_zero]
  have hy : (y,x) ∈ T.G.D := by
    by_contra hn
    exact hv (by simp [Window.Column.onGraph,hn])
  rw [he y hy (by simpa [Window.Column.onGraph,hy] using hv),mul_assoc]

theorem reference_limit (he : T.OnLeaf r x c₀)
    (hi : Tendsto (fun h => actionPoint θ h (z h)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun h => (T.changeColumn (T.resultColumn r)).first θ h (mFourierLp 2 (z h)) -
      c₀ • (T.changeColumn (T.input r)).first θ h (mFourierLp 2 (z h))) (𝓝[>] 0) (𝓝 0) := by
  have ht := Window.Column.proportional hi (T.trace_relation r he)
  have hc := (T.U.insert.continuous.tendsto 0).comp ht
  rw [map_zero] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply,map_sub,map_smul,first,ContinuousLinearMap.comp_apply,
    Window.Column.A,operator_column _ _ _ _ _ hh]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem product_limit (hn : 0 < N) (he : T.OnLeaf r x c₀)
    (hi : Tendsto (fun h => actionPoint θ h (z h)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun h => (T.changeColumn (T.input r)).second θ h (mFourierLp 2 (z h)) -
      c₀ • (T.changeColumn (T.input r)).first θ h (mFourierLp 2 (z h))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := T.product_columns r θ
  have ht : Tendsto (fun h : ℝ => K*h^N) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [zero_pow hn.ne'] using (hh.pow N).const_mul K
  have hr := squeeze_zero_norm' (hk.mono fun h hh => hh (z h)) ht
  simpa only [sub_add_sub_cancel,zero_add] using hr.add (T.reference_limit r he hi)

end BerryTabor.Canonical.Transport.Atom
