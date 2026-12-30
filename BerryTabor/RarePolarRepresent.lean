module

public import BerryTabor.RarePolarAmplitudes
public import BerryTabor.RarePolarSchur

@[expose] public section


/-!
# Graph compressions on the Fourier Hilbert space

The input gives only the matrix elements between actual L²
characters on the angle torus. Applying the angular operator bound
upgrades the scalar remainder to a norm remainder, with no change
to its order and no dependence on the incoming frequency.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K : ℕ} {θ : Offset d} {s : Amplitudes d}
    {A L : Map (Angular.Physical d) Y}

def fourier (A : Map (Angular.Physical d) Y) := through (torusUnitary d) A

omit [CompleteSpace Y] in
theorem fourier_apply (A : Map (Angular.Physical d) Y) (h : ℝ) (z : Label d) :
    fourier A h (e () (integerAction d z)) = A h (mFourierLp 2 z) := by
  change A h ((torusUnitary d).symm _) = _
  rw [← torusUnitary_mode,LinearIsometryEquiv.symm_apply_apply]

omit [CompleteSpace Y] in
theorem Graph.fourier {P : ℝ → Y →ₗ.[ℂ] Y} (h : Graph P A L) :
    Graph P (fourier A) (fourier L) :=
  ⟨h.acts.mono fun _ hh x => hh ((torusUnitary d).symm x)⟩

theorem torus_remainder {T : Family (Operator d)} {B : Label d → ℝ}
    (hs : Summable B) (hB : ∀ l, 0 ≤ B l)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖inner ℂ (e () (integerAction d (z+w))) (T h (e () (integerAction d z)))‖ ≤ B w * h^K) :
    Remainder K T := by
  have hs' : Summable (B ∘ (integerAction d).symm) := (integerAction d).symm.summable_iff.mpr hs
  apply matrix_remainder hs' (fun k => hB _)
  filter_upwards [ht] with h hh
  intro k l
  obtain ⟨z,rfl⟩ := (integerAction d).surjective k
  obtain ⟨w,rfl⟩ := (integerAction d).surjective l
  simpa only [integerAction_add,Function.comp_apply,Equiv.symm_apply_apply] using hh z w

theorem Matrices.rep (ht : Matrices K θ (pair A L) s)
    (hs : ∀ i < K, Regular (s i)) :
    RapidModes.Represents θ K (pair (fourier A) (fourier L)) (coefficients K s) where
  nice := coeff_rapid hs
  uniform := coeff_uniform hs
  trunc i hi := by simp [coefficients,truncate,not_lt.mpr hi]
  error := by
    obtain ⟨B,hB,hb,hh⟩ := matrices_pair.mp ht
    apply torus_remainder hB hb
    filter_upwards [hh] with h hv
    intro z w
    rw [Pi.sub_apply,sub_apply,inner_sub_right,coeff_entry hs,pair,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      fourier_apply,fourier_apply]
    exact hv z w

end BerryTabor.Polar
