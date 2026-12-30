module

public import BerryTabor.MatchingPatchTerms

@[expose] public section


/-!
# The unbounded Hamiltonian applied to a cutoff is bounded

The identities are proved coefficientwise for arbitrary vectors in the
Hilbert space. No spectral decomposition of the perturbed operator is
needed for the domain assertions.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Set Filter Topology
open Rare.Box (Point)
open IntegralActions (lattice coord Space)
open scoped ContDiff

variable {d m : ℕ} {f : Point d → ℝ} (θ : Offset d)

namespace TestCut

variable {D : Set (Space d)} (a : TestCut D) (hf : ContDiff ℝ ∞ f)

def product (a : TestCut D) (hf : ContDiff ℝ ∞ f) : TestCut D where
  χ x := f (coord d x) * a.χ x
  smooth := (hf.comp (coord d).contDiff).mul a.smooth
  compact := a.compact.mul_left
  inside := tsupport_mul_subset_right.trans a.inside

theorem coefficient (h : ℝ) (v : State d) (i : Index d) :
    inner ℂ (basis Unit (lattice d) i) (a.A θ h v) =
      (a.χ (h • ((i.2 : Space d) + θ h i.1)) : ℂ) * inner ℂ (basis Unit (lattice d) i) v := by
  rcases i with ⟨j,n⟩
  change inner ℂ (e j n) _ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,a.selfAdjoint,a.on_mode,
    inner_smul_left,Complex.conj_ofReal]
  rfl

theorem product_coeff (h : ℝ) (v : State d) (i : Index d) :
    inner ℂ (basis Unit (lattice d) i) ((a.product hf).A θ h v) =
      (f (location θ h i) : ℂ) * inner ℂ (basis Unit (lattice d) i) (a.A θ h v) := by
  rw [coefficient,coefficient]
  simp only [product,location,Complex.ofReal_mul,mul_assoc]

theorem range_multiplier (h : ℝ) (v : State d) (hf : ContDiff ℝ ∞ f) :
    a.A θ h v ∈ (Matching.multiplier (basis Unit (lattice d)) (f ∘ location θ h)).domain :=
  ⟨(a.product hf).A θ h v,product_coeff θ a hf h v⟩

theorem product_action (h : ℝ) (v : State d) :
    Matching.multiplier (basis Unit (lattice d)) (f ∘ location θ h)
      ⟨a.A θ h v,a.range_multiplier θ h v hf⟩ = (a.product hf).A θ h v := by
  apply Matching.coeff_ext (basis Unit (lattice d))
  intro i
  rw [Matching.multiplier_coeff,product_coeff]
  rfl

theorem product_weight (c : ℝ) (h : ℝ) (v : State d) :
    Toroidal.weighted (basis Unit (lattice d)) (f ∘ location θ h) c
      ⟨a.A θ h v,a.range_multiplier θ h v hf⟩ = (a.product (hf.add (contDiff_const (c := c)))).A θ h v := by
  apply Matching.coeff_ext (basis Unit (lattice d))
  intro i
  rw [weighted_coeff,product_coeff]
  rfl

end TestCut

namespace GrowingLower

variable (A : GrowingLower f) (hf : ContDiff ℝ ∞ f) {D : Set (Space d)} (a : TestCut D)

/-- The bounded realization of the Hamiltonian on the range of the cutoff. -/
def localized (R : ℝ → Operator d) (h : ℝ) : Operator d :=
  (a.product hf).A θ h + R h * (a.product (hf.add (contDiff_const (c := A.c)))).A θ h

theorem localized_apply (R : ℝ → Operator d) (h : ℝ) (v : State d) :
    A.general θ R h ⟨a.A θ h v,a.range_multiplier θ h v hf⟩ = A.localized θ hf a R h v := by
  unfold general localized
  erw [relative_apply,a.product_action θ hf,a.product_weight θ hf]
  rfl

end GrowingLower
end BerryTabor.Toroidal.RapidModes
