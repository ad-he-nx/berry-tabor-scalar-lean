module

public import BerryTabor.MaslovFrame

@[expose] public section


/-!
# Descent of the squared phase in local frames

A real change on the left acts simultaneously on both halves of a
Lagrangian frame, as when changing a local orthonormal frame for a fixed
horizontal and vertical splitting. The right change is a change of basis
in the Lagrangian plane. The construction permits either determinant sign.
It does not compare the oscillatory integrals in different phase variables.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complexFrame_left (A B S : Matrix ι ι ℝ) :
    complexFrame (S*A) (S*B) = Complex.ofRealHom.mapMatrix S * complexFrame A B := by
  ext i j : 2
  simp only [complexFrame, Matrix.of_apply, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change _ = (S i k : ℂ) * _
  ring

def raw (A B : Matrix ι ι ℝ) :=
  (complexFrame A B).det / conj (complexFrame A B).det

theorem raw_change (A B S R : Matrix ι ι ℝ) (hs : S.det ≠ 0) (hr : R.det ≠ 0) :
    raw (S*A*R) (S*B*R) = raw A B := by
  rw [raw, raw, complexFrame_change, complexFrame_left, Matrix.det_mul,
    Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det, map_mul, map_mul]
  change ((S.det : ℂ) * (complexFrame A B).det * (R.det : ℂ)) /
    (conj (S.det : ℂ) * conj (complexFrame A B).det * conj (R.det : ℂ)) = _
  rw [Complex.conj_ofReal, Complex.conj_ofReal,
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hr),
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs)]

variable {X J Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ]

/-- Geometric compatibility on open intersections, including translated
intersections. Only real frame matrices are compared. -/
structure Atlas (T : Translations Λ X) (J ι : Type*) [Fintype ι] [DecidableEq ι] where
  U : J → Set X
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  A : J → X → Matrix ι ι ℝ
  B : J → X → Matrix ι ι ℝ
  contA : ∀ i, ContinuousOn (A i) (U i)
  contB : ∀ i, ContinuousOn (B i) (U i)
  lagrangian : ∀ i x, x ∈ U i → Lagrangian (A i x) (B i x)
  overlap : ∀ k i j x, x ∈ U i → T.shift k x ∈ U j →
    ∃ S R : Matrix ι ι ℝ, S.det ≠ 0 ∧ R.det ≠ 0 ∧
      A j (T.shift k x) = S * A i x * R ∧ B j (T.shift k x) = S * B i x * R

namespace Atlas
variable {T : Translations Λ X} (C : Atlas T J ι)

def gauss (x : X) : Circle :=
  phase (C.lagrangian _ x (C.covers x).choose_spec)

theorem compare (k : Λ) {i j : J} {x : X} (hi : x ∈ C.U i) (hj : T.shift k x ∈ C.U j) :
    raw (C.A j (T.shift k x)) (C.B j (T.shift k x)) = raw (C.A i x) (C.B i x) := by
  obtain ⟨S, R, hs, hr, h₁, h₂⟩ := C.overlap k i j x hi hj
  rw [h₁, h₂, raw_change _ _ _ _ hs hr]

theorem local_eq {i : J} {x : X} (hi : x ∈ C.U i) :
    (C.gauss x : ℂ) = raw (C.A i x) (C.B i x) := by
  change raw (C.A (C.covers x).choose x) (C.B (C.covers x).choose x) = _
  have hx : T.shift 0 x ∈ C.U (C.covers x).choose := by
    rw [T.zero]; exact (C.covers x).choose_spec
  simpa only [T.zero] using C.compare 0 hi hx

theorem periodic (k : Λ) (x : X) : C.gauss (T.shift k x) = C.gauss x := by
  apply Circle.ext
  exact C.compare k (C.covers x).choose_spec (C.covers (T.shift k x)).choose_spec

theorem continuous : Continuous C.gauss := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i, hi⟩ := C.covers x
  have hh : ContinuousOn C.gauss (C.U i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := continuous_phase
      (a := (C.U i).domRestrict (C.A i)) (b := (C.U i).domRestrict (C.B i))
      (fun z => C.lagrangian i z.val z.property)
      (continuousOn_iff_continuous_domRestrict.mp (C.contA i))
      (continuousOn_iff_continuous_domRestrict.mp (C.contB i))
    have he : (C.U i).domRestrict C.gauss =
        fun z : C.U i => phase (C.lagrangian i z.val z.property) :=
      funext fun z => Circle.ext (C.local_eq z.property)
    rw [he]
    exact hc
  exact hh.continuousAt ((C.isOpen i).mem_nhds hi)

theorem lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    Nonempty (Lift T C.gauss) := has_lift T C.continuous C.periodic

end Atlas
end BerryTabor.Canonical.Maslov
