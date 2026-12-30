module

public import BerryTabor.MaslovRelative
public import BerryTabor.MaslovCotangent
public import BerryTabor.CanonicalPeriods
public import BerryTabor.CanonicalLiouville

@[expose] public section


/-!
# The explicit flat twist on an action box

Use the positive stationary-phase convention. Then the angular offset
is minus one quarter of the index on the basis cycles. No character
is an input to the construction for a periodic canonical map.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Set Matrix IntegralActions Toroidal Real
open Rare.Box (Label)
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

def latticeMap (d : ℕ) : Label d →+ Space d where
  toFun k := (integerAction d k : Space d)
  map_zero' := by
    apply (coord d).injective
    simp
    rfl
  map_add' x y := by rw [integerAction_add]; rfl

def twistVector (μ : Label d →+ ℤ) : Space d :=
  (-1/4:ℝ) • periodOrigin ((Int.castAddHom ℝ).comp μ)

theorem twist_coordinate (μ : Label d →+ ℤ) (i : Fin d) :
    twistVector μ i = -(μ (Pi.basisFun ℤ (Fin d) i) : ℝ) / 4 := by
  rw [twistVector, PiLp.smul_apply, periodOrigin_apply, smul_eq_mul]
  change (-1/4:ℝ) * (μ _ : ℝ) = _
  ring

theorem twist_pair (μ : Label d →+ ℤ) (k : Label d) :
    ⟪twistVector μ,(integerAction d k : Space d)⟫ = -(μ k : ℝ) / 4 := by
  rw [twistVector, real_inner_smul_left, periodOrigin_pair]
  change (-1/4:ℝ) * (μ k : ℝ) = _
  ring

theorem lattice_pair (z k : Label d) :
    ⟪(integerAction d z : Space d),(integerAction d k : Space d)⟫ =
      ((∑ i, z i * k i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx : (integerAction d z : Space d) i = (z i : ℝ) := congrFun (integerAction_coord d z) i
  have hy : (integerAction d k : Space d) i = (k i : ℝ) := congrFun (integerAction_coord d k) i
  rw [Real.inner_apply, hx, hy, Int.cast_mul]

variable {X : Type*} [TopologicalSpace X] {T : Translations (Label d) X} {g : X → Circle}

theorem flat_twist (f : Lift T g) (z k : Label d) :
    Real.fourierChar ⟪(integerAction d z : Space d) + twistVector f.index,
      (integerAction d k : Space d)⟫ * f.holonomy k = 1 := by
  rw [inner_add_left, lattice_pair, twist_pair, AddChar.map_add_eq_mul,
    Real.fourierChar_apply', Circle.exp_two_pi_mul_int, one_mul, Lift.holonomy,
    AddChar.inv_apply', Real.fourierChar_apply']
  change Circle.exp _ * (Circle.exp (-(f.index k : ℝ) * (2 * π) / 4))⁻¹ = 1
  rw [show 2 * π * (-(f.index k : ℝ)/4) = -(f.index k : ℝ) * (2 * π) / 4 by ring,
    mul_inv_cancel]

/-- Evaluate the actual oscillating exponential with the paper's unit
angle normalization. The shift is independent of h. -/
theorem cancels (f : Lift T g) (h : ℝ) (hh : h ≠ 0) (z k : Label d) (r : ℝ) :
    Complex.exp (Complex.I * π * (2 * ((r + ⟪h • ((integerAction d z : Space d)
      + twistVector f.index), (integerAction d k : Space d)⟫ : ℝ) : ℂ)) / h)
      * (f.holonomy k : ℂ) = Complex.exp (Complex.I * π * (2 * r) / h) := by
  have he (a : ℝ) :
      Complex.exp (Complex.I * π * (2 * (a : ℂ)) / h) = (Real.fourierChar (a / h) : ℂ) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  rw [he, he, real_inner_smul_left, add_div, mul_div_cancel_left₀ _ hh,
    AddChar.map_add_eq_mul, ← Circle.coe_mul, mul_assoc, flat_twist, mul_one]

variable {D : Set (Space d)} {q p : Space d × Space d → Space d}

/-- Scalar geometry on a canonical action box. The primitive and the
angle lift come from the geometric map. Vanishing of the Liouville periods
is the normalization in the manuscript. -/
theorem periodic_quantization_data (hc : Convex ℝ D) (ho : IsOpen D)
    (h : ∀ x : Cover D, CanonicalAt q p x.val)
    (hq : ∀ k (x : Space d × Space d), x.2 ∈ D →
      q (x + (latticeMap d k,0)) = q x)
    (hp : ∀ k (x : Space d × Space d), x.2 ∈ D →
      p (x + (latticeMap d k,0)) = p x)
    (x₀ J₀ : Space d) (h₀ : J₀ ∈ D)
    (hz : ∀ i, cycleIntegral (liouville q p) x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0) :
    ∃ (S : Space d × Space d → ℝ)
      (f : Lift (angleTranslations D (latticeMap d)) (gauss h)),
      (∀ x ∈ univ ×ˢ D, HasFDerivAt S (liouville q p x) x) ∧
      (∀ k x J, J ∈ D → S (x + (integerAction d k : Space d), J) = S (x,J)) ∧
      (∀ i, twistVector f.index i = -(f.index (Pi.basisFun ℤ (Fin d) i) : ℝ) / 4) ∧
      ∀ z k : Label d, Real.fourierChar ⟪(integerAction d z : Space d) + twistVector f.index,
        (integerAction d k : Space d)⟫ * f.holonomy k = 1 := by
  obtain ⟨f⟩ := periodic_lift (latticeMap d) hc ho ⟨J₀,h₀⟩ h hq hp
  have hd : DifferentiableOn ℝ (liouville q p) (univ ×ˢ D) :=
    fun x hx => ((h ⟨x,hx⟩).liouville_smooth.differentiableAt (by simp)).differentiableWithinAt
  have hs : ∀ x ∈ univ ×ˢ D, ∀ v w, fderiv ℝ (liouville q p) x v w =
      fderiv ℝ (liouville q p) x w v := fun x hx => (h ⟨x,hx⟩).liouville_closed
  have ht (k : Label d) (x J : Space d) (hJ : J ∈ D) :
      liouville q p (x + (integerAction d k : Space d),J) = liouville q p (x,J) := by
    have hu := liouville_periodic (x := (x,J)) ho hJ (hq k) (hp k)
    simp only [Prod.mk_add_mk, add_zero] at hu
    exact hu
  obtain ⟨S,hS,hP⟩ := periodic_primitive ho hc hd hs ht x₀ J₀ h₀ hz
  exact ⟨S,f,hS,hP,twist_coordinate _,flat_twist f⟩

end BerryTabor.Canonical.Maslov
