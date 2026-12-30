module

public import BerryTabor.PacketUpper
public import BerryTabor.RareRapidBands

@[expose] public section


/-! # Phase-space packets and intertwining on a bounded energy range -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}
open Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : Y →ₗ.[ℂ] Y} {t ε : ℝ}

namespace Packet

def weight (ψ : X → Y) (v : Y) (x : X) := ‖inner ℂ v (ψ x)‖^2

def error (ψ : X → Y) (H : X → ℝ) (P : Y →ₗ.[ℂ] Y) (v : P.domain) (x : X) :=
  ‖(H x : ℂ) * inner ℂ (v : Y) (ψ x) - inner ℂ (P v) (ψ x)‖^2

structure Tight (μ : Measure X) (H : X → ℝ) (P : Y →ₗ.[ℂ] Y) (R t ε : ℝ) where
  ψ : X → Y
  unit : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ 1
  finite : ∀ v, Integrable (weight ψ v) μ
  resolution : ∀ v, (∫ x, weight ψ v x ∂μ) = t * ‖v‖^2
  approximate : ∀ v : P.domain, ‖(v : Y)‖ = 1 → ‖P v‖ ≤ R →
    Integrable (error ψ H P v) μ ∧ (∫ x, error ψ H P v x ∂μ) ≤ ε * t

omit [MeasurableSpace X] in
lemma eigen_error (ψ : X → Y) (v : P.domain) {e : ℝ}
    (he : P v = (e:ℂ) • (v : Y)) :
    error ψ H P v = variance H e (weight ψ v) := by
  funext x
  rw [error,he,inner_smul_left]

  simp only [Complex.conj_ofReal,← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem Tight.frame (T : Tight μ H P (max |a| |b|) t ε) (D : DiscreteBasis P) :
    Nonempty (Frame μ H (D.band a b).read t ε) := by
  let v : (D.band a b).read.Label → Y := fun i => D.basis i.val
  have ho : Orthonormal ℂ v := D.basis.orthonormal.comp Subtype.val Subtype.val_injective
  have hd (i : (D.band a b).read.Label) :
      Integrable (variance H (D.level i.val) (weight T.ψ (v i))) μ ∧
        (∫ x, variance H (D.level i.val) (weight T.ψ (v i)) x ∂μ) ≤ ε * t := by
    have hu := T.approximate ⟨v i,D.dom i.val⟩ (ho.norm_eq_one i)
    rw [eigen_error T.ψ _ (D.eigen i.val)] at hu
    apply hu
    erw [D.eigen i.val,norm_smul,D.basis.orthonormal.norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hi : D.level i.val ∈ Icc a b := ((D.band a b).mem _).mp i.property
    exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans hi.1,
      hi.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  refine ⟨fun i => weight T.ψ (v i),fun i => T.finite _,fun i =>
    .of_forall fun x => sq_nonneg _,?_,?_,fun i => (hd i).1,fun i => (hd i).2⟩
  · intro i
    rw [T.resolution,ho.norm_eq_one,one_pow,mul_one]
  filter_upwards [T.unit] with x hx
  exact (ho.sum_inner_products_le (T.ψ x)).trans (pow_le_one₀ (norm_nonneg _) hx)

end Packet
end BerryTabor
