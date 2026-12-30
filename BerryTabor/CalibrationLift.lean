module

public import BerryTabor.CalibrationAverage
public import BerryTabor.MaslovAtlasTransport

@[expose] public section


/-!
# Lifting the interpolated phase on the angle cover

We measure the average relative to any active projection. Its exponential
is independent of that choice by evenness. The lift produces constants on
each window and a single character on the group of angle translations.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Windows
open Set Filter Topology Real Maslov

variable {X Y J Λ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup Λ]
    {T : Translations Λ X} (W : Windows T Y J)
    (ρ : PartitionOfUnity J Y univ) (hρ : ρ.IsSubordinate W.U) {i j : J} {x : X}

def gauss (x : X) :=
  Circle.exp (π * (W.average ρ x - W.sig (W.cover (W.base x)).choose x))

theorem local_eq (hi : W.base x ∈ W.U i) :
    W.gauss ρ x = Circle.exp (π * (W.average ρ x - W.sig i x)) := by
  let j := (W.cover (W.base x)).choose
  have he := W.even i j x hi (W.cover (W.base x)).choose_spec
  change Circle.exp (π * (W.average ρ x - W.sig j x)) = _
  rw [show W.average ρ x - W.sig j x =
    (W.average ρ x - W.sig i x) + (W.sig i x - W.sig j x) by ring,
    mul_add,Circle.exp_add,he,mul_one]

theorem near (hi : W.base x ∈ W.U i) : ∀ᶠ y in 𝓝 x, W.base y ∈ W.U i :=
  W.continuous.continuousAt.eventually ((W.opened i).eventually_mem hi)

include hρ in
theorem gauss_continuous : Continuous (W.gauss ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := W.cover (W.base x)
  have he : W.gauss ρ =ᶠ[𝓝 x] fun y => Circle.exp (π * (W.average ρ y - W.sig i y)) :=
    (W.near hi).mono fun _ hy => W.local_eq ρ hy
  exact (Circle.exp.continuous.continuousAt.comp
    (continuousAt_const.mul (W.difference_continuous ρ hρ hi))).congr_of_eventuallyEq he

include hρ in
theorem gauss_shift (k : Λ) (x : X) : W.gauss ρ (T.shift k x) = W.gauss ρ x := by
  obtain ⟨i,hi⟩ := W.cover (W.base x)
  have hm : W.base (T.shift k x) ∈ W.U i := by rwa [W.invariant]
  rw [W.local_eq ρ hm,W.local_eq ρ hi,W.average_shift ρ hρ,W.periodic k i x hi]

include hρ in
theorem lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    Nonempty (Lift T (W.gauss ρ)) :=
  has_lift _ (W.gauss_continuous ρ hρ) (W.gauss_shift ρ hρ)

variable (f : Lift T (W.gauss ρ))

def mismatch (i : J) (x : X) : ℝ := f.arg x - π * (W.average ρ x - W.sig i x)

def factor (i : J) (x : X) := Circle.exp (W.mismatch ρ f i x / 4)

def gauge (x : X) := Circle.exp ((f.arg x - π * W.average ρ x) / 4)

theorem factor_eq (i : J) (x : X) :
    W.factor ρ f i x = W.gauge ρ f x * Circle.exp (π / 4 * W.sig i x) := by
  rw [factor,mismatch,gauge,← Circle.exp_add]
  congr 1
  ring

theorem winding (hi : W.base x ∈ W.U i) : Circle.exp (W.mismatch ρ f i x) = 1 := by
  rw [mismatch,Circle.exp_sub,f.projects,W.local_eq ρ hi,div_self']

theorem fourth (hi : W.base x ∈ W.U i) : W.factor ρ f i x ^ 4 = 1 := by
  rw [factor,← Circle.exp_natCast_mul]
  convert W.winding ρ f hi using 2
  push_cast
  ring

include hρ in
theorem locally_constant (hi : W.base x ∈ W.U i) :
    ∀ᶠ y in 𝓝 x, W.factor ρ f i y = W.factor ρ f i x := by
  have hc : ContinuousAt (W.mismatch ρ f i) x :=
    f.continuous.continuousAt.sub (continuousAt_const.mul (W.difference_continuous ρ hρ hi))
  obtain ⟨U,hu,hx,he⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective
    (W.mismatch ρ f i x)
  filter_upwards [hc.eventually (hu.mem_nhds hx),W.near hi] with y hy hm
  have hh := he hy hx ((W.winding ρ f hm).trans (W.winding ρ f hi).symm)
  rw [factor,hh]
  rfl

include hρ in
theorem deck (hi : W.base x ∈ W.U i) (k : Λ) :
    W.factor ρ f i (T.shift k x) = W.factor ρ f i x * f.holonomy k := by
  rw [factor,factor,mismatch,mismatch,W.average_shift ρ hρ,W.periodic k i x hi,
    f.increment,Lift.holonomy,AddChar.inv_apply']
  change Circle.exp _ = Circle.exp _ * (Circle.exp (-(f.index k : ℝ) * (2 * π) / 4))⁻¹
  rw [← Circle.exp_neg,← Circle.exp_add]
  congr 1
  ring

theorem ratio (i j : J) (x : X) :
    W.factor ρ f i x * (W.factor ρ f j x)⁻¹ =
      Circle.exp (π / 4 * (W.sig i x - W.sig j x)) := by
  rw [W.factor_eq,W.factor_eq,mul_inv,mul_mul_mul_comm,mul_inv_cancel,one_mul,
    mul_sub,Circle.exp_sub,← div_eq_mul_inv]

end BerryTabor.Canonical.Calibration.Windows
