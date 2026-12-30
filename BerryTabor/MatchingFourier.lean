module

public import BerryTabor.MatchingOperator
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Fourier cutoff and quasimode residuals

Take α = 1/(τ+3). This is one of the choices allowed in the manuscript.
The cutoff is chosen so that h R^(τ+3) = 1. The error in the homological
divisor at the midpoint then fits inside the gap between the two cutoffs.
Above the cutoff we use an explicit weighted Fourier bound and the convergent
p-series on the lattice. These estimates apply to the sum of all nonconstant
coefficients of the truncated normal form.

The final construction takes the conjugation identity, the Gram estimate,
and the existence of the spectral data as inputs. It does not construct
action-angle coordinates or a Fourier integral operator.
-/

noncomputable section

namespace BerryTabor.Matching

open Filter
open scoped Topology

/-- Scalar Fourier solve of the homological equation, away from zero. -/
def generator (q : ℂ) (divisor cutoff : ℝ) : ℂ :=
  q / (Complex.I * (divisor : ℂ)) * (cutoff : ℂ)

/-- A real cutoff weight gives conjugate coefficients at opposite modes. -/
theorem generator_conj (q : ℂ) (divisor cutoff : ℝ) :
    generator (star q) (-divisor) cutoff = star (generator q divisor cutoff) := by
  simp [generator]

/-- At every mode the cutoff leaves precisely the part multiplied by 1−χ.
A zero divisor is harmless when the cutoff vanishes there. -/
theorem homological_identity (q : ℂ) (divisor cutoff : ℝ)
    (hz : divisor = 0 → cutoff = 0) :
    q - Complex.I * (divisor : ℂ) * generator q divisor cutoff = q * (1 - (cutoff : ℂ)) := by
  by_cases hd : divisor = 0
  · simp [hd, hz hd]
  have hne : Complex.I * (divisor : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hd)
  rw [generator, ← mul_assoc, mul_div_cancel₀ _ hne]
  ring

/-- The nonconstant symbol remaining after the cutoff is supported in the
resonant slab. -/
theorem homological_support (q : ℂ) (divisor cutoff width : ℝ)
    (hz : divisor = 0 → cutoff = 0) (ho : 2 * width < |divisor| → cutoff = 1)
    (hne : q - Complex.I * (divisor : ℂ) * generator q divisor cutoff ≠ 0) :
    |divisor| ≤ 2 * width := by
  by_contra! h
  exact hne (by rw [homological_identity q divisor cutoff hz, ho h]; simp)

/-- The reciprocal cutoff, useful for taking the limit at zero. -/
def mesh (τ : ℕ) (h : ℝ) : ℝ := h ^ (((τ + 3 : ℕ) : ℝ)⁻¹)

def cutoff (τ : ℕ) (h : ℝ) : ℝ := (mesh τ h)⁻¹

theorem mesh_pos (τ : ℕ) {h : ℝ} (hh : 0 < h) : 0 < mesh τ h :=
  Real.rpow_pos_of_pos hh _

theorem mesh_tendsto (τ : ℕ) : Tendsto (mesh τ) (𝓝[>] 0) (𝓝 0) := by
  have hp : (0 : ℝ) < (((τ + 3 : ℕ) : ℝ)⁻¹) := by positivity
  unfold mesh
  simpa only [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto

theorem mesh_pow (τ : ℕ) {h : ℝ} (hh : 0 < h) : mesh τ h ^ (τ + 3) = h :=
  Real.rpow_inv_natCast_pow hh.le (by omega)

theorem cutoff_pow (τ : ℕ) {h : ℝ} (hh : 0 < h) :
    h * cutoff τ h ^ (τ + 3) = 1 := by
  rw [cutoff, inv_pow, mesh_pow τ hh, mul_inv_cancel₀ hh.ne']

theorem eventually_midpoint (τ : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, C * h * cutoff τ h ^ (τ + 2) ≤ δ := by
  have ht : Tendsto (fun h => C * mesh τ h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (mesh_tendsto τ).const_mul C
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hδ)] with h hh hb
  change 0 < h at hh
  have he : h * cutoff τ h ^ (τ + 2) = mesh τ h := by
    apply (mul_right_cancel₀ (inv_pos.mpr (mesh_pos τ hh)).ne')
    rw [mul_inv_cancel₀ (mesh_pos τ hh).ne']
    change h * cutoff τ h ^ (τ + 2) * cutoff τ h = 1
    rw [mul_assoc, ← pow_succ]
    exact cutoff_pow τ hh
  rw [mul_assoc, he]
  exact hb.le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A nonzero frequency k can make a site exceptional only below the cutoff. -/
def resonant (τ : ℕ) (δ h : ℝ) (ω k : V) : Prop :=
  k ≠ 0 ∧ ‖k‖ ≤ cutoff τ h ∧ |inner ℝ k ω| * ‖k‖ ^ τ ≤ 3 * δ

/-- Frequency displacement at the Weyl midpoint. -/
theorem midpoint_bound (ω : V → V) {C h : ℝ} (hh : 0 < h)
    (hω : ∀ x y, ‖ω x - ω y‖ ≤ C * ‖x - y‖) (x k : V) :
    |inner ℝ k (ω x) - inner ℝ k (ω (x + (h / 2) • k))| ≤ C / 2 * h * ‖k‖ ^ 2 := by
  rw [← inner_sub_right, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖k‖ * ‖ω x - ω (x + (h / 2) • k)‖ := norm_inner_le_norm _ _
    _ ≤ ‖k‖ * (C * ‖x - (x + (h / 2) • k)‖) :=
      mul_le_mul_of_nonneg_left (hω _ _) (norm_nonneg _)
    _ = _ := by
      rw [← sub_sub, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < h / 2)]
      ring

/-- The extra third unit of δ in the exclusion rule protects all low modes
against the shift of the evaluation point. -/
theorem low_modes_vanish (ω : V → V) (x k : V) (τ : ℕ)
    {C h δ : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hω : ∀ x y, ‖ω x - ω y‖ ≤ C * ‖x - y‖)
    (hcut : C / 2 * h * cutoff τ h ^ (τ + 2) ≤ δ)
    (hgood : ¬ resonant τ δ h (ω x) k) (hlow : ‖k‖ ≤ cutoff τ h)
    {a : ℂ} (hsupport : a ≠ 0 → k ≠ 0 ∧
      |inner ℝ k (ω (x + (h / 2) • k))| * ‖k‖ ^ τ ≤ 2 * δ) : a = 0 := by
  by_contra ha
  obtain ⟨hk, hslab⟩ := hsupport ha
  apply hgood
  refine ⟨hk, hlow, ?_⟩
  have move := (abs_sub_abs_le_abs_sub _ _).trans (midpoint_bound ω hh hω x k)
  have he : (|inner ℝ k (ω x)| - |inner ℝ k (ω (x + (h / 2) • k))|) * ‖k‖ ^ τ ≤ δ := by
    calc
      _ ≤ C / 2 * h * ‖k‖ ^ 2 * ‖k‖ ^ τ :=
        mul_le_mul_of_nonneg_right move (pow_nonneg (norm_nonneg _) _)
      _ = C / 2 * h * ‖k‖ ^ (τ + 2) := by rw [pow_add]; ring
      _ ≤ C / 2 * h * cutoff τ h ^ (τ + 2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hlow _) (by positivity)
      _ ≤ δ := hcut
  rw [sub_mul] at he
  linarith

/-- Convert a polynomial Fourier bound into the desired power of h. -/
theorem high_coefficient_bound (τ n : ℕ) {h r A : ℝ} (hh : 0 < h)
    (hk : cutoff τ h < r) {a : ℂ}
    (hd : ‖a‖ * r ^ ((τ + 3) * n + (τ + 1)) ≤ A) :
    ‖a‖ ≤ A * h ^ n * (r⁻¹ ^ (τ + 1)) := by
  have hc : 0 < cutoff τ h := inv_pos.mpr (mesh_pos τ hh)
  have hr : 0 < r := hc.trans hk
  have hb : 1 ≤ h * r ^ (τ + 3) := by
    rw [← cutoff_pow τ hh]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hk.le _) hh.le
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr _)]
  calc
    ‖a‖ * r ^ (τ + 1) ≤ ‖a‖ * r ^ (τ + 1) * (h * r ^ (τ + 3)) ^ n :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)
    _ = ‖a‖ * r ^ ((τ + 3) * n + (τ + 1)) * h ^ n := by
      rw [mul_pow, pow_add r ((τ + 3) * n), pow_mul]
      ring
    _ ≤ A * h ^ n := mul_le_mul_of_nonneg_right hd (by positivity)

/-- The convergent majorant for the Fourier sum and for the union of
resonant slabs. At zero its term is zero by the convention for inversion. -/
def latticeWeight (L : Submodule ℤ V) (τ : ℕ) : ℝ :=
  ∑' k : L, ‖k‖⁻¹ ^ (τ + 1)

omit [InnerProductSpace ℝ V] in
theorem latticeWeight_nonneg (L : Submodule ℤ V) (τ : ℕ) : 0 ≤ latticeWeight L τ :=
  tsum_nonneg (fun _ => by positivity)

variable [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Summability and norm bound for all off-diagonal modes. Only one fixed
order of polynomial decay is required, depending on the requested power n. -/
theorem fourier_tail (τ n : ℕ) (hτ : Module.finrank ℤ L < τ + 1)
    {h A : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (a : L → ℂ) (e : L → F)
    (he : ∀ k, ‖e k‖ ≤ 1) (hlow : ∀ k, ‖k‖ ≤ cutoff τ h → a k = 0)
    (hdecay : ∀ k, ‖a k‖ * ‖k‖ ^ ((τ + 3) * n + (τ + 1)) ≤ A) :
    Summable (fun k => a k • e k) ∧
    ‖∑' k, a k • e k‖ ≤ A * latticeWeight L τ * h ^ n := by
  have hmaj : HasSum (fun k : L => A * h ^ n * (‖k‖⁻¹ ^ (τ + 1)))
      (A * h ^ n * latticeWeight L τ) :=
    (ZLattice.summable_norm_pow_inv L _ hτ).hasSum.mul_left _
  have hb (k : L) : ‖a k • e k‖ ≤ A * h ^ n * (‖k‖⁻¹ ^ (τ + 1)) := by
    by_cases hk : ‖k‖ ≤ cutoff τ h
    · rw [hlow k hk, zero_smul, norm_zero]
      positivity
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (he k)).trans
        (high_coefficient_bound τ n hh (lt_of_not_ge hk) (hdecay k))
  have hs : Summable (fun k => a k • e k) := Summable.of_norm_bounded hmaj.summable hb
  exact ⟨hs, (hs.hasSum.norm_le_of_bounded hmaj hb).trans_eq (by ring)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [CompleteSpace F] in
/-- Undo a bounded chart and the unitary conjugations. This includes the
isometric case B=1 and permits a remainder in the physical space. -/
theorem transferred_residual (U : F →ₗ[ℂ] E) (mode tail : F) (v w rem : E)
    (μ : ℝ) {B A R ε : ℝ} (hB : 0 ≤ B)
    (hU : ∀ y, ‖U y‖ ≤ B * ‖y‖) (hv : v = U mode)
    (hw : w = U ((μ : ℂ) • mode + tail) + rem)
    (htail : ‖tail‖ ≤ A * ε) (hrem : ‖rem‖ ≤ R * ε) :
    ‖w - (μ : ℂ) • v‖ ≤ (B * A + R) * ε := by
  rw [hv, hw, map_add, map_smul, add_assoc, add_sub_cancel_left]
  calc
    _ ≤ ‖U tail‖ + ‖rem‖ := norm_add_le _ _
    _ ≤ B * (A * ε) + R * ε :=
      add_le_add ((hU tail).trans (mul_le_mul_of_nonneg_left htail hB)) hrem
    _ = _ := by ring

/-- A site satisfying the small-divisor test yields a quasimode once the
diagonal-plus-remainder expansion in the model chart is supplied. -/
theorem residual_of_normal_form (τ n : ℕ) (hτ : Module.finrank ℤ L < τ + 1)
    {C h δ A B R : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ω : V → V) (x : V)
    (hω : ∀ y z, ‖ω y - ω z‖ ≤ C * ‖y - z‖)
    (hcut : C / 2 * h * cutoff τ h ^ (τ + 2) ≤ δ)
    (hgood : ∀ k : L, ¬ resonant τ δ h (ω x) (k : V))
    (a : L → ℂ) (e : L → F) (U : F →ₗ[ℂ] E) (v w rem : E) (μ : ℝ)
    (hsupport : ∀ k : L, a k ≠ 0 → (k : V) ≠ 0 ∧
      |inner ℝ (k : V) (ω (x + (h / 2) • (k : V)))| * ‖k‖ ^ τ ≤ 2 * δ)
    (hdecay : ∀ k, ‖a k‖ * ‖k‖ ^ ((τ + 3) * n + (τ + 1)) ≤ A)
    (he : ∀ k, ‖e k‖ ≤ 1) (hU : ∀ y, ‖U y‖ ≤ B * ‖y‖) (hv : v = U (e 0))
    (hw : w = U ((μ : ℂ) • e 0 + ∑' k, a k • e k) + rem)
    (hrem : ‖rem‖ ≤ R * h ^ n) :
    ‖w - (μ : ℂ) • v‖ ≤ (B * (A * latticeWeight L τ) + R) * h ^ n := by
  have hlow (k : L) (hk : ‖k‖ ≤ cutoff τ h) : a k = 0 :=
    low_modes_vanish ω x (k : V) τ hC hh hω hcut (hgood k) hk (hsupport k)
  exact transferred_residual U (e 0) _ v w rem μ hB hU hv hw
    (fourier_tail L τ n hτ hh hA a e he hlow hdecay).2 hrem

end BerryTabor.Matching
