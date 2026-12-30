module

public import BerryTabor.MaslovMetric
public import BerryTabor.MaslovHomotopy

@[expose] public section


/-!
# Invariance of Maslov holonomy under cotangent coordinate changes

At the level of tangent frames a cotangent change has A'=L A and
Lᵀ B'=B+R A with R symmetric. The deformation interpolates the metric
from I to Lᵀ L and the horizontal correction from 0 to R. It applies also
when the configuration derivative A drops rank, and does not require
orientation-preserving coordinates.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B L R : Matrix ι ι ℝ}

theorem raw_left (A B : Matrix ι ι ℝ) (hl : L.det ≠ 0) :
    raw (L*A) (L*B) = raw A B := by
  simpa only [mul_one] using raw_change A B L 1 hl (by simp)

theorem frame_path_ne (h : Lagrangian A B) (hl : L.det ≠ 0) (hr : R.IsHermitian) (a : ℝ) :
    (complexFrame (metricPath a L * A) (B + (a • R)*A)).det ≠ 0 :=
  (h.horizontal (hr.smul (IsSelfAdjoint.all a))).metric_det (metric_positive hl a)

def framePath (h : Lagrangian A B) (hl : L.det ≠ 0) (hr : R.IsHermitian) (a : ℝ) : Circle :=
  ⟨raw (metricPath a L * A) (B + (a • R)*A), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, raw, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (frame_path_ne h hl hr a))]⟩

theorem framePath_zero (h : Lagrangian A B) (hl : L.det ≠ 0) (hr : R.IsHermitian) :
    framePath h hl hr 0 = phase h := by
  apply Circle.ext
  change raw (metricPath 0 L * A) (B + ((0:ℝ) • R)*A) = raw A B
  simp [metricPath]

theorem framePath_one (h : Lagrangian A B) (hl : L.det ≠ 0) (hr : R.IsHermitian)
    {A' B' : Matrix ι ι ℝ} (h' : Lagrangian A' B')
    (ha : A' = L*A) (hb : Lᵀ * B' = B+R*A) :
    framePath h hl hr 1 = phase h' := by
  apply Circle.ext
  change raw (metricPath 1 L * A) (B + ((1:ℝ) • R)*A) = raw A' B'
  rw [← raw_left A' B' (L := Lᵀ) (by rwa [det_transpose]), hb, ha]
  simp [metricPath, mul_assoc]

variable {X Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ]
    {T : Translations Λ X}
    {a b l r a' b' : X → Matrix ι ι ℝ}

theorem framePath_continuous (h : ∀ x, Lagrangian (a x) (b x))
    (hl : ∀ x, (l x).det ≠ 0) (hr : ∀ x, (r x).IsHermitian)
    (ca : Continuous a) (cb : Continuous b) (cl : Continuous l) (cr : Continuous r) :
    Continuous (fun z : ℝ × X => framePath (h z.2) (hl z.2) (hr z.2) z.1) := by
  have hc : Continuous (fun z : ℝ × X => metricPath z.1 (l z.2)) := by
    have hu := cl.comp (continuous_snd (X := ℝ))
    exact (((continuous_const.sub continuous_fst).pow 2).smul continuous_const).add
      ((continuous_fst.pow 2).smul (hu.matrix_transpose.matrix_mul hu))
  have h₁ := hc.matrix_mul (ca.comp continuous_snd)
  have h₂ : Continuous (fun z : ℝ × X => b z.2 + (z.1 • r z.2) * a z.2) :=
    (cb.comp continuous_snd).add
      ((continuous_fst.smul (cr.comp continuous_snd)).matrix_mul (ca.comp continuous_snd))
  have hm : Continuous (fun z : ℝ × X => complexFrame (metricPath z.1 (l z.2) * a z.2)
      (b z.2 + (z.1 • r z.2) * a z.2)) := by
    apply continuous_matrix
    intro i j
    simp only [complexFrame, Matrix.of_apply]
    have h₃ := (continuous_apply j).comp ((continuous_apply i).comp h₁)
    have h₄ := (continuous_apply j).comp ((continuous_apply i).comp h₂)
    exact (Complex.continuous_ofReal.comp h₃).add
      ((Complex.continuous_ofReal.comp h₄).mul continuous_const)
  have hn (z : ℝ × X) := frame_path_ne (h z.2) (hl z.2) (hr z.2) z.1
  exact (hm.matrix_det.div hm.matrix_det.star
    (fun z => (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hn z))).subtype_mk _

/-- All four input matrix fields are periodic. The two lifts are arbitrary.
No hypothesis about agreement of angles, characters or their normalizations
is required. -/
theorem cotangent_index [ContractibleSpace X] [LocallyPathConnectedSpace X]
    (h : ∀ x, Lagrangian (a x) (b x)) (h' : ∀ x, Lagrangian (a' x) (b' x))
    (hl : ∀ x, (l x).det ≠ 0) (hr : ∀ x, (r x).IsHermitian)
    (ha : ∀ x, a' x = l x * a x) (hb : ∀ x, (l x)ᵀ * b' x = b x + r x * a x)
    (ca : Continuous a) (cb : Continuous b) (cl : Continuous l) (cr : Continuous r)
    (pa : ∀ k x, a (T.shift k x) = a x) (pb : ∀ k x, b (T.shift k x) = b x)
    (pl : ∀ k x, l (T.shift k x) = l x) (pr : ∀ k x, r (T.shift k x) = r x)
    (f : Lift T fun x => phase (h x)) (f' : Lift T fun x => phase (h' x)) :
    f.index = f'.index := by
  refine index_homotopy f f' (framePath_continuous h hl hr ca cb cl cr) ?_
    (fun x => framePath_zero _ _ _) (fun x => framePath_one _ _ _ _ (ha x) (hb x))
  intro k t x
  apply Circle.ext
  simp only [framePath, pa, pb, pl, pr]

end BerryTabor.Canonical.Maslov
