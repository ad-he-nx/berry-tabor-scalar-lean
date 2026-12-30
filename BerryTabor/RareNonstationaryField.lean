module

public import BerryTabor.RareNonstationary

@[expose] public section


/-!
# A smooth vector field for repeated integration by parts

The denominator is the sum of squares of all coordinate derivatives.
A smooth cutoff allows arbitrary critical points outside the amplitude
support. Only the lower bound on that support enters the identity.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Nonstationary
open Toroidal.Homological

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [Fintype ι]

def reciprocalAway (δ t : ℝ) : ℝ := (2/δ) * reciprocal ((2/δ)*t)

theorem reciprocalAway_smooth (δ : ℝ) : ContDiff ℝ ∞ (reciprocalAway δ) :=
  contDiff_const.mul (reciprocal_smooth.comp (contDiff_const.mul contDiff_id))

theorem reciprocalAway_eq {δ t : ℝ} (hd : 0 < δ) (ht : δ ≤ t) :
    t * reciprocalAway δ t = 1 := by
  have he : 2 ≤ 2/δ*t := by rw [div_mul_eq_mul_div,le_div_iff₀ hd]; gcongr
  rw [reciprocalAway,reciprocal,Symbol.cut_one (he.trans (le_abs_self _))]
  have hn := hd.trans_le ht
  field_simp

variable (b : Module.Basis ι ℝ E) {φ : Z → E → ℝ} {a : Z → E → ℂ}
    {δ : ℝ} {K : Set (Z × E)}

def score (φ : E → ℝ) (x : E) := ∑ i, (fderiv ℝ φ x (b i))^2

theorem score_positive {ψ : E → ℝ} {x : E} (h : fderiv ℝ ψ x ≠ 0) : 0 < score b ψ x := by
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  have he : ∃ i, fderiv ℝ ψ x (b i) ≠ 0 := by
    by_contra! hz
    exact h (ContinuousLinearMap.coe_injective (b.ext (f₁ := (fderiv ℝ ψ x).toLinearMap)
      (f₂ := (0 : E →L[ℝ] ℝ).toLinearMap) hz))
  obtain ⟨i,hi⟩ := he
  exact ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem score_family (hφ : Cube.Family φ) : Cube.Family (fun z => score b (φ z)) := by
  apply Cube.Family.sum
  intro i _
  simp only [pow_two]
  have h := hφ.derivative.clm_apply (Cube.Family.constant (contDiff_const (c := b i)))
  exact h.mul h

def component (δ : ℝ) (φ : E → ℝ) (a : E → ℂ) (i : ι) (x : E) : ℂ :=
  (fderiv ℝ φ x (b i) * reciprocalAway δ (score b φ x)) • a x

def descend (δ : ℝ) (φ : E → ℝ) (a : E → ℂ) (x : E) : ℂ :=
  ∑ i, directional (component b δ φ a i) (b i) x

theorem component_family (δ : ℝ) (hφ : Cube.Family φ) (ha : Cube.Family a) (i : ι) :
    Cube.Family (fun z => component b δ (φ z) (a z) i) :=
  ((hφ.derivative.clm_apply (Cube.Family.constant contDiff_const)).mul
    ((Cube.Family.constant (reciprocalAway_smooth δ)).comp (score_family b hφ))).smul ha

theorem descend_family (δ : ℝ) (hφ : Cube.Family φ) (ha : Cube.Family a) :
    Cube.Family (fun z => descend b δ (φ z) (a z)) :=
  Cube.Family.sum Finset.univ (u := fun i z =>
    directional (component b δ (φ z) (a z) i) (b i))
    (fun i _ => (component_family b δ hφ ha i).derivative.clm_apply
      (Cube.Family.constant contDiff_const))

def supported (a : Z → E → ℂ) (K : Set (Z × E)) := ∀ z x, (z,x) ∉ K → a z x = 0

omit [NormedSpace ℝ E] in
theorem supported.compact (ha : supported a K) (hk : IsCompact K) (z : Z) :
    HasCompactSupport (a z) :=
  HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd) fun x hx =>
    ⟨(z,x),by_contra (fun hn => hx (ha _ _ hn)),rfl⟩

omit [TopologicalSpace Z] in
theorem supported.component (ha : supported a K) (δ : ℝ) (φ : Z → E → ℝ) (i : ι) :
    supported (fun z => Nonstationary.component b δ (φ z) (a z) i) K := by
  intro z x hx
  simp [Nonstationary.component,ha z x hx]

theorem supported.descend (ha : supported a K) (hc : IsClosed K) (δ : ℝ) (φ : Z → E → ℝ) :
    supported (fun z => Nonstationary.descend b δ (φ z) (a z)) K := by
  intro z x hx
  apply Finset.sum_eq_zero
  intro i _
  have he : Nonstationary.component b δ (φ z) (a z) i =ᶠ[𝓝 x] 0 := by
    have hh : Continuous (fun x : E => (z,x)) := continuous_const.prodMk continuous_id
    filter_upwards [hh.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with y hy
    exact (ha.component b δ φ i) z y hy
  rw [directional,he.fderiv_eq]
  simp

end BerryTabor.Nonstationary
