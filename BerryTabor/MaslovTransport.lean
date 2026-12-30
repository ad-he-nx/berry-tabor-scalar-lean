module

public import BerryTabor.MaslovGraph

@[expose] public section


/-!
# Intrinsic coefficient and local constancy

The difference of the global angle and the graph angle is locally
constant. Its quarter exponential is therefore smooth in regular
projection charts, even when individual eigenvalues coalesce.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Set Topology Filter Real
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {t s : ℝ} {u : ι → ℝ}

def branch (t : ℝ) : GraphLift ι t := Classical.choice (graph_lift t)

/-- Argument of the chart factor, before division by four. -/
def discrepancy (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0) : ℝ :=
  F - (branch t).arg ⟨slope A B t,h.slope_symmetric ht⟩

def weight (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0) : Circle :=
  Circle.exp (discrepancy F h ht / 4)

theorem weight_eq (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    (N : Normal A B t u) : weight F h ht = coefficient F t u := by
  rw [weight, discrepancy, (branch t).spectral N ht, coefficient]

theorem discrepancy_exp (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    {F : ℝ} (hF : (Circle.exp F : ℂ) = raw A B) :
    Circle.exp (discrepancy F h ht) = 1 := by
  obtain ⟨u, ⟨N⟩⟩ := h.normal ht
  have he : Circle.exp F = Circle.exp (2*graphArg t u) := Circle.ext (hF.trans N.exponential.symm)
  rw [discrepancy, (branch t).spectral N ht, Circle.exp_sub, he, div_self']

theorem weight_fourth (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    {F : ℝ} (hF : (Circle.exp F : ℂ) = raw A B) : weight F h ht ^ 4 = 1 := by
  obtain ⟨u, ⟨N⟩⟩ := h.normal ht
  rw [weight_eq F h ht N]
  exact N.coefficient_fourth hF

variable {X Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ]
    {a b : X → Matrix ι ι ℝ} {F : X → ℝ}

theorem continuous_slope (ha : Continuous a) (hb : Continuous b)
    (ht : ∀ x, (a x + t • b x).det ≠ 0) :
    Continuous (fun x => slope (a x) (b x) t) := by
  have hi : Continuous (fun x => (a x + t • b x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc := (ha.add (hb.const_smul t)).continuousAt (x := x)
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun x => a x + t • b x) hc
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (ht x)
  exact hb.matrix_mul hi

theorem weight_locally_constant (h : ∀ x, Lagrangian (a x) (b x))
    (ht : ∀ x, (a x + t • b x).det ≠ 0) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous F) (hF : ∀ x, (Circle.exp (F x) : ℂ) = raw (a x) (b x)) (x : X) :
    ∀ᶠ y in 𝓝 x, weight (F y) (h y) (ht y) = weight (F x) (h x) (ht x) := by
  have hs : Continuous (fun y => discrepancy (F y) (h y) (ht y)) :=
    hc.sub ((branch t).continuous.comp
      ((continuous_slope ha hb ht).subtype_mk fun y => (h y).slope_symmetric (ht y)))
  obtain ⟨U,hu,hx,he⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective
    (discrepancy (F x) (h x) (ht x))
  filter_upwards [hs.continuousAt.eventually (hu.mem_nhds hx)] with y hy
  have hh := he hy hx ((discrepancy_exp (h y) (ht y) (hF y)).trans
    (discrepancy_exp (h x) (ht x) (hF x)).symm)
  exact congrArg (fun r : ℝ => Circle.exp (r/4)) hh

theorem Normal.change (N : Normal A B t u) (S R : Matrix ι ι ℝ)
    (hs : S.det ≠ 0) (hr : R.det ≠ 0) :
    Nonempty (Normal (S*A*R) (S*B*R) t u) := by
  refine ⟨⟨S * N.Q, N.R * R, ?_, ?_, ?_, ?_⟩⟩
  · rw [det_mul]; exact mul_ne_zero hs N.left
  · rw [det_mul]; exact mul_ne_zero N.right hr
  · calc
      _ = S * (N.Q * diagonal (fun i => 1-t*u i) * N.R) * R :=
        congrArg (fun Z => S*Z*R) N.config
      _ = _ := by simp only [mul_assoc]
  · calc
      _ = S * (N.Q * diagonal u * N.R) * R := congrArg (fun Z => S*Z*R) N.momentum
      _ = _ := by simp only [mul_assoc]

theorem weight_change {A' B' : Matrix ι ι ℝ} (F : ℝ)
    (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    (h' : Lagrangian A' B') (ht' : (A'+t • B').det ≠ 0)
    (S R : Matrix ι ι ℝ) (hs : S.det ≠ 0) (hr : R.det ≠ 0)
    (he : A' = S*A*R) (he' : B' = S*B*R) :
    weight F h' ht' = weight F h ht := by
  subst A' B'
  obtain ⟨u, ⟨N⟩⟩ := h.normal ht
  obtain ⟨N'⟩ := N.change S R hs hr
  rw [weight_eq F h ht N, weight_eq F h' ht' N']

theorem weight_jump (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    (hs : (A+s • B).det ≠ 0) (hne : s-t ≠ 0) (N : Normal A B t u) :
    weight F h hs = weight F h ht * Circle.exp (π/4 * relativeSignature t s u) := by
  obtain ⟨N'⟩ := N.shift hs
  rw [weight_eq F h ht N, weight_eq F h hs N']
  exact coefficient_jump F t s u hne (N.regular hs)

theorem weight_deck {T : Translations Λ X} {g : X → Circle} (f : Lift T g)
    (k : Λ) (x : X) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0) :
    weight (f.arg (T.shift k x)) h ht =
      weight (f.arg x) h ht * (quarter f.index k)⁻¹ := by
  obtain ⟨u, ⟨N⟩⟩ := h.normal ht
  rw [weight_eq _ h ht N, weight_eq _ h ht N]
  exact coefficient_deck f k x t u

end BerryTabor.Canonical.Maslov
