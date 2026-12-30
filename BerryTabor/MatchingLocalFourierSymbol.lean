module

public import BerryTabor.MatchingLocalFourierCommute

@[expose] public section


/-!
# The local principal matrix in configuration coordinates

For the unbounded symbol a single positive order function controls
Fourier columns. Left quantization evaluates the principal coefficient
at the input momentum. The remainder is treated separately.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label site)
open scoped ContDiff Classical

variable {d : ℕ}

def latticePoint (h : ℝ) (k : Label d) := site 0 h k

/-- Polynomial control of momentum differences, as used in the cutoff
commutator estimate. -/
def ShiftBound (p g : Point d → ℝ) :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k n,
    |g (latticePoint h (n+k)) - g (latticePoint h n)| ≤
      h * C * freq k ^ N * p (latticePoint h n)

structure Principal (d : ℕ) where
  val : Angle d → Point d → ℝ
  continuous : ∀ t, Continuous (val t)
  proper : ∀ t R, Bornology.IsBounded (val t ⁻¹' Iic R)
  weight : Point d → ℝ
  pos : ∀ ξ, 0 < weight ξ
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ t ξ, weight ξ ≤ C * (val t ξ + c)
  shift : ∀ t, ShiftBound weight (val t)
  weight_shift : ShiftBound weight weight
  mode : Label d → Point d → ℂ
  major : Label d → ℝ
  nonneg : ∀ k, 0 ≤ major k
  summable : Summable major
  control : ∀ k ξ, ‖mode k ξ‖ ≤ major k * weight ξ
  series : ∀ t ξ, HasSum (fun k => mFourier k t * mode k ξ) (val t ξ : ℂ)

def Diagonal (p : Point d → ℝ) (h : ℝ) (u v : Vec d) :=
  ∀ n, coeff v n = (p (latticePoint h n) : ℂ) * coeff u n

namespace Principal

variable (A : Principal d) {h : ℝ} {u w y : Vec d}

/-- Matrix equality, one output frequency at a time. -/
def Matrix (h : ℝ) (u y : Vec d) :=
  ∀ n, HasSum (fun k => A.mode k (latticePoint h (n-k)) * coeff u (n-k)) (coeff y n)

theorem modes (hw : Diagonal A.weight h u w) (hy : A.Matrix h u y) :
    ∃ v : Label d → Vec d, (∀ k, ‖v k‖ ≤ A.major k * ‖w‖) ∧
      HasSum (fun k => modulate k (v k)) y ∧
      ∀ t, ∃ z, Diagonal (A.val t) h u z ∧ HasSum (fun k => mFourier k t • v k) z := by
  choose v hv hn using fun k => relative_diagonal
    (p := A.weight ∘ latticePoint h) (a := A.mode k ∘ latticePoint h)
    (fun n => A.pos _) (A.nonneg k) (fun n => A.control k _) hw
  refine ⟨v,hn,?_,fun t => ?_⟩
  · have hs : Summable (fun k => modulate k (v k)) :=
      Summable.of_norm_bounded (A.summable.mul_right ‖w‖) (fun k => by
        rw [modulate_norm]; exact hn k)
    convert hs.hasSum using 1
    apply Matching.coeff_ext mFourierBasis
    intro n
    apply (hy n).unique
    have hu := coeff_sum hs.hasSum n
    simp only [modulate_coeff,hv,Function.comp_apply] at hu
    exact hu
  have hs : Summable (fun k => mFourier k t • v k) :=
    Summable.of_norm_bounded (A.summable.mul_right ‖w‖) (fun k => by
      rw [norm_smul,unit_norm,one_mul]; exact hn k)
  refine ⟨_,fun n => ?_,hs.hasSum⟩
  apply (coeff_sum hs.hasSum n).unique
  convert (A.series t (latticePoint h n)).mul_right (coeff u n) using 1
  funext k
  have he : coeff (mFourier k t • v k) n = mFourier k t * coeff (v k) n :=
    inner_smul_right _ _ _
  rw [he,hv,Function.comp_apply,mul_assoc]

theorem variation {t s : Angle d} {b : Label d → ℝ}
    (hs : Summable (fun k => b k * A.major k))
    (hb : ∀ k, ‖mFourier k t - mFourier k s‖ ≤ b k) (ξ : Point d) :
    |A.val t ξ - A.val s ξ| ≤ (∑' k, b k * A.major k) * A.weight ξ := by
  let f (k : Label d) := (mFourier k t - mFourier k s) * A.mode k ξ
  have he : HasSum f ((A.val t ξ - A.val s ξ : ℝ):ℂ) := by
    rw [Complex.ofReal_sub]
    simpa only [f,sub_mul] using (A.series t ξ).sub (A.series s ξ)
  rw [← Real.norm_eq_abs,← Complex.norm_real,← he.tsum_eq,← tsum_mul_right]
  have h (k) : ‖f k‖ ≤ b k * A.major k * A.weight ξ := by
    unfold f
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (hb k) (A.control _ _) (norm_nonneg _) ((norm_nonneg _).trans (hb _))
  have hh := Summable.of_nonneg_of_le (fun k => norm_nonneg _) h (hs.mul_right _)
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum h (hs.mul_right _))

end Principal
end BerryTabor.Toroidal.FourierLocal
