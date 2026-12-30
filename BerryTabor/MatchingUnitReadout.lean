module

public import BerryTabor.MatchingUnitQuantum

@[expose] public section


/-!
# An intrinsic formulation of the cube law

The process does not depend on how a finite spectrum was enumerated.
In particular, one may use any enumeration of the real eigenvalues of
the Fourier multiplier repeated according to eigenspace dimensions.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Topology Filter
open scoped Classical

def Spectrum.multiplicity (X : Spectrum) (r : ℝ) :=
  (Finset.univ.filter (fun i => X.level i = r)).card

theorem Counting.translate_eq {X Y : Spectrum}
    (hm : ∀ r, X.multiplicity r = Y.multiplicity r) (F : ℝ → ℝ) (ε : ℝ) :
    translate X F ε = translate Y F ε := by
  let e (r : ℝ) : {i // X.level i = r} ≃ {i // Y.level i = r} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact hm r)
  have he (A B : Counting) (h : A.μ = B.μ) : A = B := by
    cases A; cases B; congr
  funext u
  apply he
  change Measure.sum (fun i => Measure.dirac ((F (X.level i) - u) / ε)) =
    Measure.sum (fun j => Measure.dirac ((F (Y.level j) - u) / ε))
  rw [Measure.sum_fintype,Measure.sum_fintype, ← (Equiv.ofFiberEquiv e).sum_comp]
  simp only [Equiv.ofFiberEquiv_map e]

theorem PhaseBand.law_eq (V : PhaseBand) {X Y : Spectrum}
    (hm : ∀ r, X.multiplicity r = Y.multiplicity r) (ε : ℝ) :
    V.law X ε = V.law Y ε := by
  rw [law,law,Counting.translate_eq hm]

namespace Rare.Box.UnitGrid

variable {d : ℕ}

/-- Only eigenspace dimensions matter when reporting the true spectrum. -/
def Readout (H : Point d → ℝ) (s : ℝ → Shift d) (Y : ℝ → Spectrum) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r : ℝ, (Y h).multiplicity r =
    Module.finrank ℂ (Matching.eigenspace (hamiltonian h (s h) H) r)

theorem spectrum_readout (H : Point d → ℝ) (s : ℝ → Shift d) :
    Readout H s (fun h => spectrum H h (s h)) :=
  Eventually.of_forall fun h r => (multiplicity h (s h) H r).symm

theorem Readout.law {H : Point d → ℝ} {s : ℝ → Shift d} {Y : ℝ → Spectrum}
    (hy : Readout H s Y) (V : PhaseBand)
    (ht : Tendsto (fun h => V.law (spectrum H h (s h)) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Tendsto (fun h => V.law (Y h) (h^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  apply ht.congr'
  filter_upwards [hy,spectrum_readout H s] with h hh hs
  exact V.law_eq (fun r => (hs r).trans (hh r).symm) _

theorem operator_poisson {H : Point d → ℝ} {r : Profile} (hd : 0 < d) (hf : Continuous H)
    (hp : (volume.restrict (core 0 1)).map H =
      volume.withDensity fun x => ENNReal.ofReal (r.r x))
    (s : ℝ → Shift d) (hl : RationalLaw d (fun h => spectrum H h (s h)) r)
    {Y : ℝ → Spectrum} (hy : Readout H s Y) :
    Tendsto (fun h => (phase H hf).law (Y h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  hy.law _ (poisson hd hf hp s hl)

end Rare.Box.UnitGrid
end BerryTabor
