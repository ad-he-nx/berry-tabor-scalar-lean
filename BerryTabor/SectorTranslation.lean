module

public import BerryTabor.SectorCharacters

@[expose] public section


/-! # The unitary action is actual translation on Haar L² -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]

local instance shiftMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance shiftProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


local instance shiftHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

def shift (g : Group d N) : TorusSpace (Fin d) →ₗᵢ[ℂ] TorusSpace (Fin d) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left volume (vector g))

theorem value_translate (k : Label d) (g : Group d N) (x : UnitAddTorus (Fin d)) :
    mFourier k (vector g + x) = value k g * mFourier k x := by
  simp only [value, mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem shift_apply (g : Group d N) (f : TorusSpace (Fin d)) :
    (⇑(shift g f)) =ᵐ[volume] fun x => f (vector g + x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left volume (vector g))


theorem shift_basis (g : Group d N) (k : Label d) :
    shift g (mFourierBasis k) = value k g • mFourierBasis k := by
  rw [coe_mFourierBasis]
  apply Lp.ext
  have ht := (measurePreserving_add_left volume (vector g)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_mFourierLp 2 k)
  filter_upwards [shift_apply g (mFourierLp 2 k),ht,Lp.coeFn_smul (value k g) (mFourierLp 2 k),
    coeFn_mFourierLp 2 k] with x hx he hf hk
  rw [hx,hf,Pi.smul_apply,hk]
  exact he.trans (value_translate k g x)


theorem shift_coeff (g : Group d N) (k : Label d) (x : TorusSpace (Fin d)) :
    inner ℂ (mFourierBasis k) (shift g x) = value k g * inner ℂ (mFourierBasis k) x := by
  have h := (shift g).inner_map_map (mFourierBasis k) (mFourierBasis k)
  rw [shift_basis,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp mFourierBasis.orthonormal,ite_eq_left rfl,mul_one] at h
  have hh := (shift g).inner_map_map (mFourierBasis k) x
  rw [shift_basis,inner_smul_left] at hh
  rw [← hh,← mul_assoc,mul_comm (value k g),h,one_mul]

end BerryTabor.Sector
