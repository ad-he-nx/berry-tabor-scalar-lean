module

public import BerryTabor.RareRectangle
public import BerryTabor.RarePhysical

@[expose] public section


/-!
# Small blocks from regular action slices and exposed coefficients

The reference density is specified by the exact pushforward of action
measure on the full rectangles. The retained lattice cells are compared
via their image measures, using one scalar coefficient for the first
moment and two for collisions.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Rare.Scale

/-- Uniform constants in the coefficient and longitudinal derivative
estimates and in the geometric volume bounds. -/
structure Bounds where
  C : ℝ
  W : ℝ
  D : ℝ
  R : ℝ
  V : ℝ
  F : ℝ
  S : ℝ
  m : ℝ
  L : ℝ
  T : ℝ
  D_nonneg : 0 ≤ D
  R_nonneg : 0 ≤ R
  S_nonneg : 0 ≤ S
  m_pos : 0 < m
  L_nonneg : 0 ≤ L

namespace Bounds

variable (B : Bounds)

def energy := 4 * (B.W + B.C * B.D)
def height := 2 * B.C
def variation := 4 * (B.W + B.C * B.D + B.C) * B.R

def error (l u δ η d : ℝ) :=
  (u-l)⁻¹ * d + Slices.cost B.m B.L δ η (2 * (u-l)⁻¹) B.T

lemma error_limit (l u : ℝ) {δ η d : ℝ → ℝ}
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0)) (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => B.error l u (δ h) (η h) (d h)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (((hδ.const_mul B.L).add hη).div_const (B.m^2)).add
    ((hδ.const_mul (2 * (2 * (u-l)⁻¹))).div_const B.m)
  simpa [error,Slices.cost] using (hd.const_mul (u-l)⁻¹).add (ht.const_mul B.T)

end Bounds

/-- Data at one h. Images are required to agree as measures, not at every
energy. Density estimates and lattice quadrature bounds are conclusions. -/
structure Regular (M : Model) (r : Profile) (n : ℕ) (P : Parameters) (B : Bounds)
    (h δ η d : ℝ) where
  grid : GridInput M n P h
  X : M.SiteField h (A P.a h) B.C B.W B.D B.R
  joint : X.Joint
  area : (∑ q, ∑ i ∈ M.active q, X.μ.real (X.cell q i)) ≤ B.V
  faces : (∑ q, ∑ i ∈ M.active q, |h^(n+2) - X.μ.real (X.cell q i)|) ≤ B.F * h / width P.β h
  cube : ∀ q, Nonempty (Model.SiteField.CubeSlice (X.image q) (B.S * width P.β h^(n+1)))
  rectangle : Rectangle X.kept r B.m B.L δ η B.T d
  δ_nonneg : 0 ≤ δ
  η_nonneg : 0 ≤ η

variable {M : Model} {r : Profile} {n : ℕ} {P : Parameters} {B : Bounds} {h δ η d l u : ℝ}

def Regular.input (H : Regular M r n P B h δ η d) (hlu : l < u)
    (hh : 0 < h) (hw : h ≤ width P.β h) :
    M.CellInput (Band.physical hlu) r.r (h^(n+2))
      (B.energy / A P.a h ^ 2) (B.height / A P.a h)
      (B.variation * h / A P.a h ^ 2) (max P.V B.V)
      (B.F * h / width P.β h) (B.S * width P.β h^(n+1)) (B.error l u δ η d) := by
  have ha := mul_pos P.a_pos (Probe.amplitude_pos (dyadicScale h))
  have hA : 0 < A P.a h := ha
  have hc := H.X.w.C_nonneg
  have hW := H.X.w.W_nonneg
  have hD := B.D_nonneg
  have hR := B.R_nonneg
  have hs := B.S_nonneg
  have hw' := hh.trans_le hw
  have hr := mul_nonneg hR hh.le
  let t := H.X.cells hr
  refine {
    toCells := t
    K_nonneg := by unfold Bounds.energy; positivity
    C_nonneg := by unfold Bounds.height; positivity
    D_nonneg := by unfold Bounds.variation; positivity
    S_nonneg := by positivity
    card := ?_
    volume := H.area.trans (le_max_right _ _)
    faces := H.faces
    slice := ?_
    integrable_error := ?_
    projection := ?_ }
  · have hg := H.grid.grid.siteMass_le hh hw H.grid.regular
    unfold Lattice.siteMass at hg
    rw [H.grid.active] at hg
    exact (hg.trans H.grid.cubes).trans (le_max_left _ _)
  · intro q e
    obtain ⟨Y⟩ := H.cube q
    exact H.X.cube_bound H.joint q Y e
  · have hi : Integrable t.total (Band.physical hlu).μ :=
      (H.X.total_continuous (hRh := hr) H.joint).integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
    obtain ⟨K,hK⟩ := r.bounded
    refine (hi.sub ((integrable_const K).mono' r.measurable.aestronglyMeasurable ?_)).abs
    exact ae_of_all _ fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (r.nonneg e)]; exact hK e
  · have : IsFiniteMeasure H.X.kept := by
      unfold Model.SiteField.kept Model.SiteField.image
      infer_instance
    exact H.rectangle.error hlu B.m_pos B.L_nonneg H.δ_nonneg H.η_nonneg
      (H.X.total_continuous H.joint) H.X.total_nonneg (H.X.total_image H.joint)

/-- Uniform hypotheses on a family of retained lattices. δ and η bound the
changes of the action levels and their longitudinal derivatives, d bounds the
discarded volume. No rate of convergence to zero is prescribed. -/
structure Family (M : ℝ → Model) (r : Profile) (n : ℕ) where
  P : Parameters
  B : Bounds
  δ : ℝ → ℝ
  η : ℝ → ℝ
  d : ℝ → ℝ
  change : Tendsto δ (𝓝[>] 0) (𝓝 0)
  derivative : Tendsto η (𝓝[>] 0) (𝓝 0)
  removed : Tendsto d (𝓝[>] 0) (𝓝 0)
  regular : ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (Regular (M h) r n P B h (δ h) (η h) (d h))

namespace Family

variable {Y : ℝ → Model} (H : Family Y r n)

def estimates (hlu : l < u) : Estimates (Band.physical hlu) r.r n Y where
  params := H.P
  K := H.B.energy
  C := H.B.height
  D := H.B.variation
  V := max H.P.V H.B.V
  F := H.B.F
  S := H.B.S
  T h := H.B.error l u (H.δ h) (H.η h) (H.d h)
  projection := H.B.error_limit _ _ H.change H.derivative H.removed
  grid := by
    filter_upwards [H.regular] with h hh
    obtain ⟨G⟩ := hh
    exact ⟨G.grid⟩
  cells := by
    filter_upwards [H.regular, eventually_regular H.P.a_pos H.P.κ_pos H.P.β_pos n H.P.D]
      with h hh hs
    obtain ⟨G⟩ := hh
    exact ⟨G.input hlu hs.1 hs.2.2.1⟩

include H in
theorem smallBlocks (hlu : l < u) (p : Test) :
    SmallBlocks (Band.physical hlu) r p (n+2) Y :=
  (H.estimates hlu).smallBlocks p

include H in
theorem conditional_limit (hlu : l < u) (p : Test) :
    Tendsto (conditionalAverage (Band.physical hlu) p (n+2) Y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e, r.laplace p e ∂uniformBand l u)) :=
  (H.smallBlocks hlu p).limit

end Family
end BerryTabor.Rare.Scale
