module

public import BerryTabor.RarePolarMatrix
public import BerryTabor.RarePolarRecipe
public import BerryTabor.RareRapidOpenSymbols

@[expose] public section


/-!
# From real amplitudes to Weyl expansion coefficients

The amplitudes on a compactly cut chart can be arbitrary away from
the patch. For the principal term the Fourier transform of an angular
constant is the zero-mode multiplier.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d K k : ℕ} {s : Amplitudes d}

theorem fourier_constant (z : Label d) (c : ℂ) :
    mFourierCoeff (fun _ : Angle d => c) z = if z = 0 then c else 0 := by
  have hh := (orthonormal_iff_ite.mp orthonormal_mFourier) z 0
  simp only [ContinuousMap.inner_toLp,← mFourier_neg,← mFourier_add,zero_add] at hh
  rw [mFourierCoeff]
  simp only [smul_eq_mul,integral_mul_const]
  rw [hh]
  split <;> simp

theorem mode_constant (H : Space d → ℝ) :
    modes (fun x _ => H x) = Symbol.principal (fun _ => H) (lattice d) := by
  funext j x l
  cases j
  obtain ⟨z,rfl⟩ := (integerAction d).surjective l
  have he : integerAction d (0 : Label d) = 0 :=
    add_left_cancel (a := integerAction d 0)
      (by rw [← integerAction_add,add_zero,add_zero])
  have hz : integerAction d z = 0 ↔ z = 0 := by
    rw [← he,(integerAction d).injective.eq_iff]
  rw [modes_apply,label_integerAction,fourier_constant]
  simp [Symbol.principal,hz]

def coefficients (K : ℕ) (s : Amplitudes d) : Series d :=
  truncate K (fun i => modes (s i))

theorem coeff_rapid (hs : ∀ i < K, Regular (s i)) (i : ℕ) : RapidModes (coefficients K s i) := by
  rw [coefficients,truncate]
  split
  · exact (hs i (by assumption)).rapid
  exact RapidModes.zero

theorem coeff_uniform (hs : ∀ i < K, Regular (s i)) (i : ℕ) :
    RapidModes.Uniform (coefficients K s i) := by
  rw [coefficients,truncate]
  split
  · exact (hs i (by assumption)).uniform
  exact RapidModes.Uniform.zero

theorem coeff_entry (hs : ∀ i < K, Regular (s i)) (θ : Offset d) (h : ℝ) (z w : Label d) :
    inner ℂ (e () (integerAction d (z+w)))
      (expand θ K (coefficients K s) h (e () (integerAction d z))) = entry K θ s h z w := by
  rw [integerAction_add,RapidModes.expand_entry θ h K (coeff_rapid hs),entry]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coefficients,truncate,ite_eq_left (Finset.mem_range.mp hi),modes_apply,label_integerAction]

def rawAmplitude {O : Set (Space d)} (p : OpenPrescription O k) (H H₀ : Space d → ℝ) :
    Amplitudes d := fun i =>
  if i = 0 then fun x _ => H₀ x else fun x => p.lowerOrder i (jet k (fun _ => H) () x)

theorem raw_modes {O : Set (Space d)} (p : OpenPrescription O k) (H : Space d → ℝ) (i : ℕ) :
    modes (rawAmplitude p H H i) = p.raw H i := by
  by_cases hi : i = 0
  · simp [rawAmplitude,hi,OpenPrescription.raw,mode_constant]
  simp [rawAmplitude,hi,OpenPrescription.raw]

theorem gram_modes {O : Set (Space d)} (p : OpenPrescription O k) (H : Space d → ℝ) (i : ℕ) :
    modes (rawAmplitude p H 1 i) = gramSeries (p.raw H) i := by
  by_cases hi : i = 0
  · rw [gramSeries,ite_eq_left hi,rawAmplitude,ite_eq_left hi,mode_constant]
    rfl
  simp [rawAmplitude,hi,OpenPrescription.raw,gramSeries]

theorem mode_germ {x : Space d} {f f' : Space d → Angle d → ℝ}
    (h : f =ᶠ[𝓝 x] f') : RapidModes.AgreeAt () () x (modes f) (modes f') := by
  unfold RapidModes.AgreeAt
  filter_upwards [h] with y hy
  funext l
  simp only [modes_apply,hy]

end BerryTabor.Polar
