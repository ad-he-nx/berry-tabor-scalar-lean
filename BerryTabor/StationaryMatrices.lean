module

public import BerryTabor.StationaryFamily
public import BerryTabor.RarePolarMatrix

@[expose] public section


/-! # From transverse phase integrals to the torus matrix estimate

Evaluating a local stationary phase expansion at the shifted action midpoint
gives the incoming and outgoing Fourier matrix elements of the compression.
The finite critical jets have to agree with the Fourier coefficients of the
angular symbols. An additional negligible error is allowed.
-/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d K : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def midpoint (θ : Offset d) (h : ℝ) (z w : Label d) :=
  mid θ h (integerAction d w) () (integerAction d z)

/-- The input is an oscillatory integral before expansion. -/
structure Compression (K : ℕ) (θ : Offset d) (A L : Polar.Map (Angular.Physical d) Y)
    (s : Polar.Amplitudes d) where
  localForm : Expansion (Space d) (Label d)
  symbols : ∀ i < K, ∀ x w, localForm.coeff i x w =
    mFourierCoeff (fun t => (s i x t : ℂ)) w
  residual : ∃ C : Label d → ℝ, Summable C ∧ (∀ w, 0 ≤ C w) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖inner ℂ (A h (mFourierLp 2 (z+w))) (L h (mFourierLp 2 z)) -
        localForm.value h (midpoint θ h z w) w‖ ≤ C w * h^K

variable {θ : Offset d} {A L : Polar.Map (Angular.Physical d) Y} {s : Polar.Amplitudes d}

theorem Compression.matrices (F : Compression K θ A L s) :
    Polar.Matrices K θ (Polar.pair A L) s := by
  rw [Polar.matrices_pair]
  obtain ⟨C,hC,hc,he⟩ := F.residual
  obtain ⟨B,hB,hb,hf⟩ := F.localForm.error K
  refine ⟨_,hC.add hB,fun w => add_nonneg (hc w) (hb w),?_⟩
  filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with h he (hh : 0 < h) (hh' : h < 1)
  intro z w
  have ht := hf h hh hh'.le (midpoint θ h z w) w
  have hs : (∑ j ∈ Finset.range K, (h:ℂ)^j * F.localForm.coeff j (midpoint θ h z w) w) =
      Polar.entry K θ s h z w :=
    Finset.sum_congr rfl fun j hj => congrArg (fun c : ℂ => (h:ℂ)^j * c)
      (F.symbols j (Finset.mem_range.mp hj) _ w)
  rw [hs] at ht
  change _ ≤ (C w + B w) * h^K
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (he z w) ht)

end BerryTabor.Stationary
