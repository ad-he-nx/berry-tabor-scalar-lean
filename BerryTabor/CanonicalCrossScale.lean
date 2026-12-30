module

public import BerryTabor.CanonicalCross

@[expose] public section


/-! # Exact volume and h-scaling in a two-patch scalar product -/
noncomputable section
namespace BerryTabor.Canonical.Cross
open MeasureTheory Stationary
open scoped ComplexConjugate

def perm (d : ℕ) : E (d+(d+d)) ≃ₗᵢ[ℝ] WithLp 2 (E d × E (d+d)) :=
  (LinearIsometryEquiv.piLpCongrLeft (p := 2) (𝕜 := ℝ) (E := ℝ)
    (finSumFinEquiv (m := d) (n := d+d)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

def split (d : ℕ) : Split d :=
  ((perm d).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)).trans
    ((ContinuousLinearEquiv.refl ℝ (E d)).prodCongr (Bilinear.split d))

theorem split_volume (d : ℕ) : MeasurePreserving (split d) volume volume :=
  ((MeasurePreserving.id (volume : Measure (E d))).prod (Bilinear.split_volume d)).comp
    ((WithLp.volume_preserving_ofLp _ _).comp (perm d).measurePreserving)

def weight (d : ℕ) (t s h : ℝ) :=
  conj (columnScale d t h) * columnScale d s h

theorem scaling (d : ℕ) {t s h : ℝ} (ht : 0 < t) (hs : 0 < s) (hh : 0 < h) :
    ‖weight d t s h‖ * h^d = (Real.sqrt (t^d))⁻¹ * (Real.sqrt (s^d))⁻¹ := by
  rw [weight,norm_mul,RCLike.norm_conj,columnScale,columnScale,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),mul_pow,mul_pow,Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ s^d)]
  have he : Real.sqrt (h^d) ≠ 0 := by positivity
  rw [mul_inv,mul_inv]
  calc
    _ = (Real.sqrt (t^d))⁻¹ * (Real.sqrt (s^d))⁻¹ *
        (((Real.sqrt (h^d))^2)⁻¹ * h^d) := by rw [← inv_pow]; ring
    _ = _ := by rw [Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity),mul_one]

end BerryTabor.Canonical.Cross

namespace BerryTabor.Nonstationary
open Filter Set Topology IntegralActions Toroidal UnitAddTorus MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {X : Type*} {S T : Set X} {L R : Set (Space d)}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {θ η : Offset d} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every mixed integral in the overlap of two finite sums is retained. -/
theorem Overlap.sum {A : ι → Polar.Map (Angular.Physical d) Y}
    {B : κ → Polar.Map (Angular.Physical d) Y}
    (ho : ∀ i j, Overlap θ η (A i) (B j) L R S T) :
    Overlap θ η (∑ i, A i) (∑ j, B j) L R S T := by
  classical
  choose m p hp using fun i j => ho i j
  let I := Σ ij : ι × κ, Fin (m ij.1 ij.2)
  let e := Fintype.equivFin I
  let term (i : I) := p i.1.1 i.1.2 i.2
  refine ⟨Fintype.card I,fun k => term (e.symm k),?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hp i)] with h hh
  intro z w hz hw
  rw [← Equiv.sum_comp e (fun k => (term (e.symm k)).value h z w)]
  simp only [Finset.sum_apply,sum_apply,Equiv.symm_apply_apply]
  rw [sum_inner]
  simp only [inner_sum,fun i j => hh i j z w hz hw]
  unfold I at *
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]

end BerryTabor.Nonstationary
