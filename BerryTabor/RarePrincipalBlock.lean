module

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import BerryTabor.RarePrincipal

@[expose] public section


/-!
# Core and longitudinal data for principal symbols

In an identity chart the affine coordinate offset has the same differences
as the action. The correction of order h is zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BerryTabor.Rare.Box

lemma axis_derivative {n : ℕ} (x : Point (n+1)) (u : ℝ) :
    HasDerivAt (along x) (axis (n+1)) u := by
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simpa [along,axis] using hasDerivAt_id' u
  | succ k => simpa [along,axis] using hasDerivAt_const (x := u) (x k.succ)

lemma partial_along {n : ℕ} {f : Point (n+1) → ℝ} (x : Point (n+1))
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (f ∘ along x) (partial₀ f x) (x 0) :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (axis_derivative x _)
    (along_eq (x := x) (y := x) (fun _ => rfl)).symm

namespace Principal

variable {d n : ℕ} {Z : Type} [TopologicalSpace Z]

lemma zero_correction {D : ℝ} (hD : 0 ≤ D) :
    Probe.ParameterBounds (d := d) (fun _ => 0) D where
  nonneg := hD
  smooth := contDiff_const
  first _ _ := by simpa using hD
  second x _ := by
    have he : fderiv ℝ (fun _ : Probe.Parameters d => (0 : ℝ)) = fun _ => 0 := by
      funext y
      exact (hasFDerivAt_const (0 : ℝ) y).fderiv
    rw [he, (hasFDerivAt_const (0 : Probe.Parameters d →L[ℝ] ℝ) x).fderiv]
    exact (norm_zero (E := Probe.Parameters d →L[ℝ] Probe.Parameters d →L[ℝ] ℝ)).le.trans hD

variable (G : Principal d Z)

def block (z : Z) (C : Probe.Chart d (Point d)) (q : Probe.Cell d)
    {x : Point d} {r A : ℝ} (hA : 0 < A) (ha : A ≤ 1) (hs : core x r ⊆ core 0 1)
    (hc : ∀ y ∈ core x r, C.Core q y)
    (hi : ∀ y ∈ core 0 1, ∀ i, C.coord i y = y i) : Block x r A 1 G.D 1 where
  chart := C
  q := q
  amp := A
  H := G.F z
  R _ _ := 0
  hA := hA
  ha := ha
  hb := zero_le_one
  hD := G.D_nonneg
  hκ := zero_lt_one
  lower := le_rfl
  upper := by simp
  chart_core := hc
  scale := by
    intro w hw y hy i
    rw [hi w (hs hw),hi y (hs hy),one_mul]
    exact ⟨le_rfl, (coordinate_le _ _ _).trans (le_mul_of_one_le_left (norm_nonneg _) G.D_ge)⟩
  measurable := (G.smooth z).continuous.measurable
  correction := measurable_const
  jacobian := by simp
  regular _ := zero_correction G.D_nonneg
  H_lip _ hw _ hy := G.value_lip z (hs hw) (hs hy)
  R_bound _ _ _ _ := by simpa using G.D_nonneg
  R_lip _ _ _ _ _ _ := by simpa using mul_nonneg G.D_nonneg (norm_nonneg _)
  mixed _ _ _ _ _ _ := by simpa using mul_nonneg G.D_nonneg (norm_nonneg _)

lemma block_level (z : Z) (C : Probe.Chart d (Point d)) (q : Probe.Cell d)
    {x : Point d} {r A : ℝ} (hA : 0 < A) (ha : A ≤ 1) (hs : core x r ⊆ core 0 1)
    (hc : ∀ y ∈ core x r, C.Core q y) (hi : ∀ y ∈ core 0 1, ∀ i, C.coord i y = y i)
    (h : ℝ) (y : Point d) (v : Probe.CoeffVector d) :
    (G.block z C q hA ha hs hc hi).level h y v = G.F z y + A * C.affine q v y := by
  simp [Block.level, Probe.Chart.level, block]

variable (H : Principal (n+1) Z)

lemma slope (z : Z) {x : Point (n+1)} {r : ℝ} (hs : core x r ⊆ core 0 1) :
    Slope (H.F z) x r H.m := by
  intro y hy
  have hd := partial_along y ((H.smooth z).differentiable (by simp) y)
  exact ⟨hd.differentiableAt,hd.deriv.symm ▸ (H.lower z y (hs hy)).trans (le_abs_self _)⟩

end Principal
end BerryTabor.Rare.Box
