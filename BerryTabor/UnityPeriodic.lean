module

public import BerryTabor.UnityBlendMixed

@[expose] public section


/-! # Broad elliptic estimates from Euclidean complete symbols -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}

namespace EuclideanEstimates

namespace Frame

variable (W : Frame V O o)


def symbol (W : Frame V O o) (q : ℝ → E d → E d → ℂ) (h : ℝ) (ξ : Point d) :=
  W.extend (inCoordinates q h ξ)

theorem at_point {x : E d} (hx : x ∈ V) (h : ℝ) (ξ : E d) :
    W.symbol q h (coord d ξ) (torus x) = q h ξ x := by
  rw [symbol,W.at_torus _ hx,inCoordinates,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem real (ha : EuclideanEstimates q O r) (t : Angle d) (ξ : Point d) :
    (W.symbol q 0 ξ t).im = 0 := by
  have he (y) (hy : (coord d).symm y ∈ O) : (inCoordinates q 0 ξ y).im = 0 :=
    ha.real _ hy _
  let y := coord d (rep o t)
  change (W.blend (inCoordinates q 0 ξ) y).im = 0
  by_cases hm : y ∈ tsupport W.mask
  · simp [blend,he _ W.base,he _ (W.region y hm)]
  simp [blend,image_eq_zero_of_notMem_tsupport hm,he _ W.base]

theorem elliptic (ha : EuclideanEstimates q O r) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ∀ t ξ, symbolWeight r ξ ≤ C * ((W.symbol q 0 ξ t).re + c) := by
  obtain ⟨C,c,hC,hc,he⟩ := ha.elliptic
  refine ⟨C,c,hC,hc,fun t ξ => ?_⟩
  have hh (y) (hy : (coord d).symm y ∈ O) :
      symbolWeight r ξ ≤ C * ((inCoordinates q 0 ξ y).re + c) := by
    have hu := he _ hy ((coord d).symm ξ)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hu
  let y := coord d (rep o t)
  change symbolWeight r ξ ≤ C * ((W.blend (inCoordinates q 0 ξ) y).re + c)
  by_cases hm : y ∈ tsupport W.mask
  · simp only [blend,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.sub_re]
    linarith only [mul_le_mul_of_nonneg_left (hh _ W.base) (sub_nonneg.mpr (W.range y).2),
      mul_le_mul_of_nonneg_left (hh _ (W.region y hm)) (W.range y).1]
  simpa [blend,image_eq_zero_of_notMem_tsupport hm] using hh _ W.base

theorem broad (ha : EuclideanEstimates q O r) :
    BroadEstimates (W.symbol q) (fun t ξ => (W.symbol q 0 ξ t).re) r where
  positive := ha.positive
  initial t ξ := by apply Complex.ext <;> simp [W.real ha t ξ]
  elliptic := W.elliptic ha
  smooth := W.smooth_periodic ha.toEuclideanBounds
  derivative := W.derivative ha.toEuclideanBounds
  mixed := W.mixed ha.toEuclideanBounds
  remainder := W.remainder ha.toEuclideanBounds

end Frame

theorem periodic (ha : EuclideanEstimates q O r)
    (hc : IsCompact (closure V)) (hv : closure V ⊆ O)
    (ho : IsOpen O) (hi : O ⊆ interior (cell o)) (hne : O.Nonempty) :
    ∃ b f, BroadEstimates b f r ∧ Coordinate.PeriodicOn V q b ∧
      ∀ x ∈ V, ∀ ξ, f (torus x) (coord d ξ) = (q 0 ξ x).re := by
  obtain ⟨W⟩ := frame hc hv ho hi hne
  refine ⟨_,_,W.broad ha,.of_forall fun h ξ x hx => (W.at_point hx h ξ).symm,?_⟩
  intro x hx ξ
  exact congrArg Complex.re (W.at_point hx _ _)

end EuclideanEstimates
end BerryTabor.Toroidal.FourierLocal
