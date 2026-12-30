module

public import BerryTabor.StationaryProfileExpansion
public import BerryTabor.RarePhaseSum

@[expose] public section


/-! # The Fourier coefficients as compact families of functions of the base point -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]

open IntegralActions Toroidal
open Rare.Box (Label)

namespace Profile
variable (A : Profile P m)

def partialAlong (v : P) : Profile P m where
  toFamily := A.variation (v,0)
  L := A.L
  bound := A.bound
  active p d x h := by
    have he : A.a =ᶠ[𝓝 ((p,d),x)] 0 := by
      filter_upwards [continuous_fst.fst.continuousAt.preimage_mem_nhds
        (A.bound.isClosed.isOpen_compl.mem_nhds h)] with u hu
      exact A.active _ _ _ hu
    change fderiv ℝ A.a _ _ = _
    rw [he.fderiv_eq]
    simp

def mode (d : Label m → P) (k : lattice m) (x : P) :=
  𝓕 (A.bundle (x,d ((integerAction m).symm k))) (k : E m)

omit [FiniteDimensional ℝ P] in
theorem inactive_mode (d : Label m → P) (k : lattice m) {x : P} (hx : x ∉ A.L) :
    A.mode d k x = 0 := by
  have he (v : P) : A.bundle (x,v) = 0 := by
    ext y
    exact A.active x v y hx
  rw [mode,he,FourierTransform.fourier_zero]
  rfl

theorem zeroth (d : Label m → P) {R : ℝ} (hd : ∀ w, ‖d w‖ ≤ R) (N : ℕ) :
    ∃ B : lattice m → ℝ, Summable B ∧ ∀ k x,
      ‖A.mode d k x‖ * (1+‖k‖)^N ≤ B k := by
  obtain ⟨S,hS,he⟩ := A.compact_range R
  obtain ⟨B,hB,_,hb⟩ := frequency_bound N hS
  refine ⟨B ∘ (integerAction m).symm,(integerAction m).symm.summable_iff.mpr hB,?_⟩
  intro k x
  obtain ⟨w,rfl⟩ := (integerAction m).surjective k
  rw [mul_comm,mode,Function.comp_apply,Equiv.symm_apply_apply]
  exact hb _ (he x (d w) (hd w)) w

end Profile
end BerryTabor.Stationary
