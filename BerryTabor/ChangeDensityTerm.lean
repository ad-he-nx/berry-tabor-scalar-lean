module

public import BerryTabor.ChangeDensityAngular
public import BerryTabor.ChangeDensityUnique

@[expose] public section


/-!
# Principal coefficient of the existing mixed term

The additional neighbourhood is chosen before the amplitude. It is
contained in the ordinary admissible domain. The angular transform used
by Term.result is left unchanged. Fourier uniqueness transfers both the
diagonal formula and the zero extension to this actual transform.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

namespace Overlap
variable (U : Overlap d)

def principalRegion := (angular_exact_density U.G U.H U.F U.change U.smooth U.smooth'
  U.agree).choose ∩ U.domain

theorem principal_near : U.principalRegion ∈ 𝓝 U.base :=
  inter_mem (angular_exact_density U.G U.H U.F U.change U.smooth U.smooth'
    U.agree).choose_spec.1 U.near

def diagonalInput (x : E d × E d) := diagonalData U.q U.p U.Q U.P U.s U.t U.a x

def phaseCorrection := signatureFactor U.q U.p U.Q U.P U.s U.t U.a

def localized {A : Data d → ℂ} (ha : ContDiff ℝ ∞ A)
    (hi : tsupport A ⊆ U.principalRegion) : Term d :=
  ⟨U,A,hi.trans inter_subset_right,ha⟩

theorem principal :
    ∃ X ∈ 𝓝 U.a, ∃ m : E d × E d → ℝ,
      (∀ x ∈ X, U.G.z (project U.q U.p U.t x) = x ∧
        leadingMagnitude U.q U.p U.Q U.P U.F U.s U.t x (m x)) ∧
      ∀ (A : Data d → ℂ) (ha : ContDiff ℝ ∞ A) (hi : tsupport A ⊆ U.principalRegion),
      let R := (U.localized ha hi).result
      (∀ x ∈ X, R.b (diagPoint x) =
        (U.phaseCorrection : ℂ) * (m x • A (U.diagonalInput x))) ∧
      (∀ x ∉ X, R.b (diagPoint x) = 0) := by
  obtain ⟨X,hX,m,hm,hf⟩ := (angular_exact_density U.G U.H U.F U.change U.smooth U.smooth'
    U.agree).choose_spec.2
  refine ⟨X,hX,m,hm,fun A ha hi => ?_⟩
  let T := U.localized ha hi
  let R := T.result
  obtain ⟨b,hb,hc,hin,hout,he⟩ := hf A (hi.trans inter_subset_left) ha
  let B : AngularOutput d := ⟨b,hb,hc⟩
  have hh (h : ℝ) (hp : 0 < h) (I J : E d) :
      R.evaluate h I J = (B.scale (U.phaseCorrection : ℂ)).evaluate h I J := by
    have hu : U.contribution A h I J = R.evaluate h I J := T.eval h hp I J
    rw [← hu,contribution,he h hp,B.scale_eval]
    change ((h:ℂ)^d * (U.phaseCorrection:ℂ) * angularIntegral b h I J) / (h:ℂ)^d =
      (U.phaseCorrection:ℂ) * angularIntegral b h I J
    rw [mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))]
  have hu (x : E d × E d) : R.b (diagPoint x) = (U.phaseCorrection : ℂ) * b (diagPoint x) :=
    R.diagonal_unique (B.scale (U.phaseCorrection : ℂ)) hh x.2 x.1
  change (∀ x ∈ X, R.b (diagPoint x) = _) ∧ (∀ x ∉ X, R.b (diagPoint x) = 0)
  constructor
  · intro x hx
    rw [hu,hin x hx]
    rfl
  · intro x hx
    rw [hu,hout x hx,mul_zero]

end Overlap
end BerryTabor.Canonical.Transport
