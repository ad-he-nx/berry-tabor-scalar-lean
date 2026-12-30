module

public import BerryTabor.RarePolarTest

@[expose] public section


/-!
# Lifting a compact complex angular amplitude

The factor is quantized on the right, with no transport equation.
The outgoing Gram column tends to the corresponding character, so
the scalar pairing recovers each Fourier coefficient of the factor.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label Point)

local instance polarFactorMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance polarFactorProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K : ℕ} {D : Set (Space d)} {p : Series d} {θ : Offset d}
    {A : Map (Angular.Physical d) Y}

structure Factor (D : Set (Space d)) where
  f : Space d → Angle d → ℂ
  smooth : ContDiff ℝ ∞ (fun q : Space d × Point d => f q.1 (project q.2))
  compact : ∃ S ⊆ D, IsCompact S ∧ ∀ x ∉ S, ∀ t, f x t = 0

namespace Factor

variable (b : Factor D)

theorem regular : Regular b.f := by
  obtain ⟨S,_,hs,h⟩ := b.compact
  exact ⟨b.smooth,S,hs,h⟩

def harmonics : Modes Unit (Space d) (lattice d) := fun _ x k => Angular.coeff b.f k x

theorem uniform : RapidModes.Uniform b.harmonics := by
  intro j
  obtain ⟨S,_,hs,h⟩ := b.compact
  exact ⟨S,hs,fun k x hx => by simp [harmonics,Angular.coeff,avg,h x hx]⟩

theorem rapid : RapidModes b.harmonics where
  good k := by
    refine ⟨fun _ => b.regular.coeff_smooth k,fun j => ?_⟩
    obtain ⟨S,hS,hv⟩ := b.uniform j
    exact HasCompactSupport.of_support_subset_isCompact hS
      fun x hx => by_contra fun hn => hx (hv k x hn)
  decay n N := by
    obtain ⟨C,hC,hb⟩ := b.regular.decay n N
    exact ⟨C,hC,fun _ => hb⟩

def op (θ : Offset d) : Family (Operator d) := fun h => quant θ h b.harmonics

theorem represented (θ : Offset d) (K : ℕ) :
    RapidModes.Represents θ K (b.op θ) (mono K 0 b.harmonics) := by
  have he : b.op θ = basic θ 0 b.harmonics := by
    funext h
    simp [op,basic,liftPower]
  rw [he]
  exact RapidModes.basic_rep θ K 0 b.rapid b.uniform

theorem within (K : ℕ) : Within (mono K 0 b.harmonics) D := by
  obtain ⟨S,hS,hc,h⟩ := b.compact
  intro x hx i
  unfold RapidModes.AgreeAt
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (show x ∉ S from fun h => hx (hS h))]
    with y hy
  funext k
  unfold mono
  split <;> simp [harmonics,Angular.coeff,avg,h y hy]

def lift (θ : Offset d) (A : Map (Angular.Physical d) Y) :=
  after A (pullFamily (torusUnitary d) (b.op θ))

omit [CompleteSpace Y] in
theorem lift_apply (θ : Offset d) (A : Map (Angular.Physical d) Y) (h : ℝ) (x : State d) :
    fourier (b.lift θ A) h x = fourier A h (b.op θ h x) := by
  change A h (pulled (torusUnitary d) (b.op θ h) ((torusUnitary d).symm x)) = _
  rw [pulled_symm]
  rfl

theorem entry (θ : Offset d) (x : Space d) (w : Label d) (h : ℝ) :
    inner ℂ (e () (moving θ x h))
      (b.op θ h (e () (moving θ x h - integerAction d w))) =
    Angular.coeff b.f (integerAction d w) (Stationary.midpoint θ h (incoming θ x w h) w) := by
  have he := RapidModes.quant_entry θ h b.rapid () (integerAction d (incoming θ x w h))
    (integerAction d w)
  rw [← integerAction_add,incoming_add,incoming_eq] at he
  rw [Stationary.midpoint,incoming_eq]
  exact he

theorem limit (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) {x : Space d} (hx : x ∈ D) (w : Label d) :
    Tendsto (signal θ A (b.lift θ A) x w) (𝓝[>] (0:ℝ))
      (𝓝 (mFourierCoeff (b.f x) w)) := by
  obtain ⟨B,hB,hb⟩ := leading_column hk hp hu ho hx
  obtain ⟨V,hV,hv⟩ := RapidModes.quant_bound θ b.rapid
  let c (h : ℝ) := Angular.coeff b.f (integerAction d w)
    (Stationary.midpoint θ h (incoming θ x w h) w)
  have hc : Tendsto c (𝓝[>] (0:ℝ)) (𝓝 (mFourierCoeff (b.f x) w)) := by
    have hh := (b.regular.coeff_smooth (integerAction d w)).continuous.continuousAt
      (x := x)
    have ht := hh.tendsto.comp (midpoint_limit θ x w)
    simpa only [Angular.coeff,avg,label_integerAction,mFourierCoeff,c,Function.comp_def] using ht
  have hl : Tendsto (fun h => c h - signal θ A (b.lift θ A) x w h)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => B*h*V) (𝓝[>] 0) (𝓝 0) := by
      have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hz.const_mul B).mul_const V
    apply squeeze_zero_norm' _ hh
    filter_upwards [hb,hv] with h hb hv
    dsimp only [c]
    rw [← b.entry,signal,b.lift_apply,
      ← ContinuousLinearMap.adjoint_inner_left (fourier A h),← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hb ?_ (norm_nonneg _)
      ((norm_nonneg _).trans hb))
    refine ((b.op θ h).le_opNorm _).trans ?_
    rw [e_norm,mul_one]
    simpa [op] using hv
  simpa using hc.sub hl

end Factor
end BerryTabor.Polar
