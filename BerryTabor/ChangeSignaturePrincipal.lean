module

public import BerryTabor.ChangeSignatureDeck
public import BerryTabor.ChangeSignatureAngular
public import BerryTabor.ChangeDensityTerm

@[expose] public section


/-!
# Phase-corrected principal symbol of the existing mixed term

Both column factors are fixed before the amplitude. Their product
removes the geometric signature in the diagonal coefficient and the
same product multiplies the actual angular integral at every positive h.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology Stationary Inertia
open scoped ContDiff ComplexConjugate

namespace Overlap
variable {d : ℕ} (U : Overlap d)

def multiplier (z : Circle) : ℂ :=
  conj (corrected z U.q U.p U.t U.a : ℂ) * (corrected z U.Q U.P U.s U.a : ℂ)

theorem multiplier_cancel (z : Circle) : U.multiplier z * (U.phaseCorrection : ℂ) = 1 := by
  rw [multiplier,phaseCorrection,signatureFactor,
    ← ratio z,← Circle.coe_inv_eq_conj,← Circle.coe_mul,← Circle.coe_mul]
  have hi (u v : Circle) : (u⁻¹*v)*(u*v⁻¹) = 1 := by
    calc
      _ = (u⁻¹*u)*(v*v⁻¹) := by ac_rfl
      _ = 1 := by simp
  rw [hi,Circle.coe_one]

def correctedOutput (z : Circle) {A : Data d → ℂ} (ha : ContDiff ℝ ∞ A)
    (hi : tsupport A ⊆ U.principalRegion) : AngularOutput d :=
  (U.localized ha hi).result.scale (U.multiplier z)

theorem corrected_eval (z : Circle) {A : Data d → ℂ} (ha : ContDiff ℝ ∞ A)
    (hi : tsupport A ⊆ U.principalRegion) (h : ℝ) (hh : 0 < h) (I J : E d) :
    (U.correctedOutput z ha hi).evaluate h I J = U.multiplier z * U.contribution A h I J := by
  rw [correctedOutput,AngularOutput.scale_eval,← (U.localized ha hi).eval h hh I J]
  rfl

theorem corrected_principal :
    ∃ X ∈ 𝓝 U.a, ∃ m : E d × E d → ℝ,
      (∀ x ∈ X, U.G.z (project U.q U.p U.t x) = x ∧
        leadingMagnitude U.q U.p U.Q U.P U.F U.s U.t x (m x)) ∧
      ∀ (z : Circle) (A : Data d → ℂ) (ha : ContDiff ℝ ∞ A) (hi : tsupport A ⊆ U.principalRegion),
      let R := U.correctedOutput z ha hi
      (∀ x ∈ X, R.b (diagPoint x) = m x • A (U.diagonalInput x)) ∧
      (∀ x ∉ X, R.b (diagPoint x) = 0) := by
  obtain ⟨X,hX,m,hm,hA⟩ := U.principal
  refine ⟨X,hX,m,hm,fun z A ha hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := hA A ha hi
  dsimp only [correctedOutput,AngularOutput.scale]
  constructor
  · intro x hx
    rw [h₁ x hx,← mul_assoc,U.multiplier_cancel,one_mul]
  · intro x hx
    rw [h₂ x hx,mul_zero]

end Overlap
end BerryTabor.Canonical.Transport
