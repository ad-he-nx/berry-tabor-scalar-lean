module

public import BerryTabor.MaslovPrincipal

@[expose] public section


/-!
# Corrected mixed products from scalar canonical data

Apply Geometry.assemble and Compatible.principal_overlap on the same
action box. The two smooth half-densities are chosen before the test
amplitude, its support, the auxiliary parameters and the expansion order.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov.Geometry
open Stationary Filter Topology PhaseBridge Set
open Rare.Box (Label)
open scoped ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {q p : E d × E d → E d}
    {a b u v : E d × E d} {s t : ℝ} {C : Geometry D q p} {f : C.Branch}
    {S : E d × E d → ℝ}

theorem Compatible.principal_overlap (data : C.Compatible S f) (x : Cover D) (k : Label d)
    (G : Patch q p a t) (H : Patch q p b s)
    (hu : u ∈ G.D) (hv : v ∈ H.D) (hx : G.z u = x.val) (hy : H.z v = (shift k x).val)
    (hG : Deck.Aligned G S) (hH : Deck.Aligned H S) :
    let L := recenterAt G hu hx
    let R := recenterAt H hv hy
    ∃ B A, HalfAmplitude L B ∧ HalfAmplitude R A ∧
      ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z],
        Principal L s (weighted C f x k L R) (onLattice C f) B A Z := by
  intro L R
  obtain ⟨B,hB⟩ := half_extension L
  obtain ⟨A,hA⟩ := half_extension R
  refine ⟨B,A,hB,hA,?_⟩
  intro Z _ _ _
  have he := data.expansion x k Z G H hu hv hx hy hG hH
  exact principal_series L (liftGenerator R (C.matchAt k x) 0) hB
    (half_lift R (C.matchAt k x) hA) he

/-- Exact cancellation of the two column scales, the stationary power of
h, and the remaining constant in the angular principal coefficient. -/
theorem column_normalization (d : ℕ) {h : ℝ} (ht : 0 < t) (hs : 0 < s) (hh : 0 < h) :
    conj (((Real.sqrt ((t*h)^d))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((s*h)^d))⁻¹ : ℝ) : ℂ)
      * (h:ℂ)^d * (Real.sqrt ((s*t)^d) : ℂ) = 1 := by
  rw [Complex.conj_ofReal]
  have he : Real.sqrt ((t*h)^d) * Real.sqrt ((s*h)^d) =
      h^d * Real.sqrt ((s*t)^d) := by
    rw [← Real.sqrt_mul (by positivity),← mul_pow,
      show t*h*(s*h) = h^2 * (s*t) by ring,mul_pow,← pow_mul,
      mul_comm 2, pow_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have he' : (Real.sqrt ((t*h)^d))⁻¹ * (Real.sqrt ((s*h)^d))⁻¹ *
      h^d * Real.sqrt ((s*t)^d) = 1 := by
    rw [← mul_inv,mul_assoc,he,inv_mul_cancel₀ (by positivity)]
  exact_mod_cast he'

end BerryTabor.Canonical.Maslov.Geometry
