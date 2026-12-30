module

public import BerryTabor.MatchingChartProfile

@[expose] public section


/-! # Integral action coordinates with the Euclidean metric -/
noncomputable section
namespace BerryTabor.IntegralActions
open MeasureTheory Set
open Rare.Box (Point core Label)

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev coord (d : ℕ) : Space d ≃L[ℝ] Point d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

abbrev integer (d : ℕ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

abbrev lattice (d : ℕ) := ZLattice.comap ℝ (integer d) (coord d).toLinearMap

variable {d : ℕ}

lemma dim (d : ℕ) : Module.finrank ℝ (Space d) = d := by simp [Space]

lemma preserving (d : ℕ) : MeasurePreserving (coord d) :=
  PiLp.volume_preserving_ofLp _

lemma covolume (d : ℕ) : ZLattice.covolume (lattice d) volume = 1 := by
  rw [lattice,ZLattice.covolume_comap _ volume volume (preserving d),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain _ _),
    ZSpan.volume_real_fundamentalDomain,← Pi.basisFun_det_apply,Module.Basis.det_self,abs_one]

lemma member (x : Space d) :
    x ∈ lattice d ↔ ∃ z : Label d, coord d x = fun a => (z a : ℝ) := by
  change coord d x ∈ integer d ↔ _
  rw [integer,Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr,mem_range]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z,funext fun a => (hz a).symm⟩
  · rintro ⟨z,hz⟩ i
    exact ⟨z i,(congrFun hz i).symm⟩

end BerryTabor.IntegralActions
