module

public import BerryTabor.RareSite
public import BerryTabor.RareCells

@[expose] public section


/-!
# From coefficient exposure to the cell hypotheses

The lower bound used in the coefficient slot is A/2. A larger amplitude
may occur in a different chart. The constants for both the energy and
action variation are explicit.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

/-- On the plateau, the one-dimensional level map consists of an affine
principal part and a uniformly smooth remainder multiplied by h. -/
structure ScalarAffine (h A D : ℝ) where
  c : ℝ
  B : ℝ
  R : ℝ → ℝ
  J : ℝ → ℝ
  lower : A ≤ B
  derivative : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt R (J u) u
  bounded : ∀ u ∈ Icc (-1 : ℝ) 1, |J u| ≤ D
  lip : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, |J u - J v| ≤ D * |u-v|

namespace ScalarAffine

variable {h A D : ℝ} (X : ScalarAffine h A D)

def branch (hA : 0 < A) (hh : 0 ≤ h) (hs : h*D ≤ A/2) : Branch (-1) 1 (A/2) where
  f u := X.c + X.B * u + h * X.R u
  J u := X.B + h * X.J u
  endpoints := by norm_num
  pos := by positivity
  derivative := by
    intro u hu
    simpa [Pi.add_def] using! (((hasDerivAt_id' u).const_mul X.B).const_add X.c).add
      ((X.derivative u hu).const_mul h)
  lower := by
    intro u hu
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (X.bounded u hu)).1 hh
    linarith only [X.lower,hl,hs]

lemma regular {hA : 0 < A} {hh : 0 ≤ h} {hs : h*D ≤ A/2} :
    (X.branch hA hh hs).Regular 1 := by
  intro u hu v hv
  change |X.B + h * X.J u - (X.B + h * X.J v)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hh, one_mul]
  exact (mul_le_mul_of_nonneg_left (X.lip u hu v hv) hh).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))

end ScalarAffine

namespace Model

/-- A common exposure law and differentiable scalar branches on the action
cells. Finiteness and disjointness are only needed for retained labels. -/
structure SiteField (M : Model) (h A C W D R : ℝ) where
  Z : Type
  [mZ : MeasurableSpace Z]
  μ : Measure Z
  cell : M.Q → M.I → Set Z
  measurable : ∀ q, ∀ i ∈ M.active q, MeasurableSet (cell q i)
  finite : ∀ q, ∀ i ∈ M.active q, μ (cell q i) < ⊤
  disjoint : ∀ q, (↑(M.active q) : Set M.I).PairwiseDisjoint (cell q)
  center : M.Q → M.I → Z
  V : M.Q → Type
  [mV : ∀ q, MeasurableSpace (V q)]
  ν : ∀ q, Measure (V q)
  [prob : ∀ q, IsProbabilityMeasure (ν q)]
  w : Weight (-1) 1 C W
  [law : IsProbabilityMeasure w.law]
  x : ∀ q, Z → M.U q → ℝ
  at_center : ∀ q, ∀ i ∈ M.active q, x q (center q i) = M.level q i
  site : ∀ q z, Site (ν q) w (M.law q) (x q z) (A/2) D
  density_measurable : ∀ q e, Measurable (fun z => (site q z).mix.mean e)
  diff : ∀ q, ∀ i ∈ M.active q, ∀ z ∈ cell q i, ∀ᵐ v ∂ν q, ∀ u ∈ Icc (-1 : ℝ) 1,
    |((site q (center q i)).branch v).f u - ((site q z).branch v).f u| ≤ R*h
  jacobian : ∀ q, ∀ i ∈ M.active q, ∀ z ∈ cell q i, ∀ᵐ v ∂ν q, ∀ u ∈ Icc (-1 : ℝ) 1,
    |((site q (center q i)).branch v).J u - ((site q z).branch v).J u| ≤ R*h

attribute [instance] SiteField.mZ SiteField.mV SiteField.prob SiteField.law

variable {M : Model} {h A C W D R : ℝ} (X : M.SiteField h A C W D R)

def SiteField.cells (hRh : 0 ≤ R*h) :
    M.Cells (4 * (W + C * D) / A^2) (2 * C / A) (4 * (W + C * D + C) * R * h / A^2) where
  Z := X.Z
  μ := X.μ
  cell := X.cell
  measurable := X.measurable
  finite := X.finite
  disjoint := X.disjoint
  center := X.center
  ρ q z := (X.site q z).mix.mean
  integrable := by
    intro q i hi e
    have hc : IntegrableOn (fun _ => C / (A/2)) (X.cell q i) X.μ :=
      integrableOn_const (X.finite q i hi).ne
    refine hc.mono' (X.density_measurable q e).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((X.site q z).mix.nonneg e)]
    exact (X.site q z).bound e
  marginal := by
    intro q i hi
    have hx : Measurable (X.x q (X.center q i)) := X.at_center q i hi ▸ M.measurable q i
    have hm := (X.site q (X.center q i)).marginal hx
    rw [← X.at_center q i hi]
    rw [← show (W + C * D) / (A / 2)^2 = 4 * (W + C * D) / A^2 by ring]
    exact hm
  bounded := by
    intro q i hi e
    exact ((X.site q (X.center q i)).bound e).trans_eq (by ring)
  oscillation := by
    intro q i hi z hz e
    exact ((X.site q (X.center q i)).oscillation (X.site q z) hRh
      (X.diff q i hi z hz) (X.jacobian q i hi z hz) e).trans_eq (by ring)

end Model
end BerryTabor.Rare
