module

public import BerryTabor.BilinearPull
public import BerryTabor.StationaryFamilyFlow

@[expose] public section


/-! # Exact smooth substitution into the oscillatory integral

The semiclassical parameter may itself occur in the amplitude.
This gives a smooth representative through h = 0 instead of only
a separate pointwise expansion at each parameter.
-/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × E m → ℝ} {a : P × E m × E m → ℂ}

variable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) (ha : ContDiff ℝ ∞ a)
    (τ : P →L[ℝ] ℝ)

def family (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) (ha : ContDiff ℝ ∞ a) :
    Stationary.Family P (m+m) where
  a := pull f a
  smooth := regular hf ha
  K := Prod.snd '' tsupport (pull f a)
  compact := (compact hf hc).image continuous_snd
  support p x h := image_eq_zero_of_notMem_tsupport fun hx => h ⟨(p,x),hx,rfl⟩

def symbol (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) (ha : ContDiff ℝ ∞ a)
    (τ : P →L[ℝ] ℝ) :=
  (family hf hc ha).value (signs m) τ

include hf hc ha

theorem smooth_symbol : ContDiff ℝ ∞ (symbol hf hc ha τ) :=
  (family hf hc ha).smooth_value _ _

theorem exact_symbol (p : P) (hp : 0 < τ p) :
    symbol hf hc ha τ p = integral f a p (τ p) := by
  rw [change hf hc ha p hp,integral_eq_evolve signs_ne hp.ne']
  rfl

theorem zero_symbol (p : P) (hp : τ p = 0) :
    symbol hf hc ha τ p = a (p,0,mean f (p,0)) := by
  unfold symbol Stationary.Family.value
  rw [hp,flow_zero]
  change amplitude hf hc ha p 0 = _
  simpa only [jet_zero] using leading hf hc ha p


theorem supported (p : P) (hp : ∀ x, a (p,x) = 0) : symbol hf hc ha τ p = 0 := by
  have he : (family hf hc ha).bundle p = 0 := by
    ext x
    exact hp _
  change functional (signs m) (τ p) ((family hf hc ha).bundle p) = _
  rw [he,map_zero]

theorem compact_symbol : HasCompactSupport (symbol hf hc ha τ) := by
  refine HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst) ?_
  intro p hp
  by_contra hn
  exact hp (supported hf hc ha τ p fun x => image_eq_zero_of_notMem_tsupport
    fun hx => hn ⟨(p,x),hx,rfl⟩)

end BerryTabor.Bilinear

