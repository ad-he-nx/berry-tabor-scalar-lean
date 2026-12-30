module

public import BerryTabor.TransverseCombine
public import BerryTabor.RareNonstationaryUniform

@[expose] public section


/-!
# Discarding the entire noncritical part of a mixed overlap

Only the critical points at h = 0 need to be covered. No uniform
gradient lower bound or finite-order remainder is assumed.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff

abbrev Integration (d : ℕ) := E d × E d × E d
abbrev Arena (d : ℕ) := PairBase d × Integration d

namespace Integral
variable {d n : ℕ} {a : Arena d → ℂ} {φ : Arena d → ℝ}

instance volume_haar (d : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Integration d)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure (E d)).prod
    ((volume : Measure (E d)).prod (volume : Measure (E d))))
  have he : Measure.IsAddHaarMeasure (volume : Measure (E d)) := by infer_instance
  have he2 := Measure.prod.instIsAddHaarMeasure (volume : Measure (E d)) (volume : Measure (E d))
  exact Measure.prod.instIsAddHaarMeasure _ _

def slice {Y : Type} (f : Arena d → Y) (p : PairBase d) (v : Integration d) := f (p,v)

theorem family {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Arena d → Y}
    (hf : ContDiff ℝ ∞ f) : Cube.Family (slice f) :=
  (Cube.Family.constant hf).comp
    ((Cube.Family.param continuous_id).prodMk (Cube.Family.constant contDiff_id))

def stationary (φ : Arena d → ℝ) (u : Arena d) :=
  u.1.1 = 0 ∧ fderiv ℝ (slice φ u.1) u.2 = 0

theorem closed (hp : ContDiff ℝ ∞ φ) : IsClosed {u | stationary φ u} :=
  (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const).inter
    (isClosed_eq (family hp).derivative.continuous continuous_const)

def value (φ : Arena d → ℝ) (a : Arena d → ℂ) (h : ℝ) (I J : E d) :=
  Nonstationary.osc volume (slice φ (h,I,J)) (slice a (h,I,J)) h / (h:ℂ)^d

theorem away (hp : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hn : ∀ x ∈ tsupport a, ¬stationary φ x) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ I J, ‖value φ a h I J‖ ≤ B*h^N := by
  let time (u : Arena d) := u.1.1
  have ht : Continuous time := continuous_fst.comp continuous_fst
  let K := tsupport a ∩ time ⁻¹' {0}
  have hk : IsCompact K := IsCompact.inter_right hc (isClosed_singleton.preimage ht)
  let V := {u : Arena d | fderiv ℝ (slice φ u.1) u.2 ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun (family hp).derivative.continuous continuous_const
  obtain ⟨χ,hχ,hkχ,hi,h1⟩ := Critical.smooth_mask hk (U := V)
    (fun x hx => ho.mem_nhds (fun hz => hn _ hx.1 ⟨hx.2,hz⟩))
  let T := tsupport a ∩ (interior {x | χ x = 1})ᶜ
  have hT : IsCompact T := IsCompact.inter_right hc isOpen_interior.isClosed_compl
  have hz : (0:ℝ) ∉ time '' T := by
    rintro ⟨u,hu,he⟩
    exact hu.2 (mem_interior_iff_mem_nhds.mpr (h1 u ⟨hu.1,he⟩))
  let b := χ • a
  have hb : ContDiff ℝ ∞ b := hχ.smul ha
  have ks : HasCompactSupport b := hkχ.smul_right
  have hne : ∀ u ∈ tsupport b, fderiv ℝ (slice φ u.1) u.2 ≠ 0 :=
    fun _ hu => hi (tsupport_smul_subset_left _ _ hu)
  obtain ⟨B,hB,h⟩ := Nonstationary.decay volume (family hp) (family hb) ks hne (N+d)
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    ((hT.image ht).isClosed.isOpen_compl.mem_nhds hz)] with r (hr : 0 < r) hzero I J
  have he : slice a (r,I,J) = slice b (r,I,J) := by
    funext x
    change a ((r,I,J),x) = χ ((r,I,J),x) • a ((r,I,J),x)
    by_cases hx : ((r,I,J),x) ∈ tsupport a
    · have hχ1 : ((r,I,J),x) ∈ interior {x | χ x = 1} :=
        by_contra fun hu => hzero ⟨_,⟨hx,hu⟩,rfl⟩
      rw [show χ ((r,I,J),x) = 1 from (interior_subset hχ1 : ((r,I,J),x) ∈ {x | χ x = 1}),one_smul]
    rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
  rw [value,he,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
    div_le_iff₀ (by positivity),mul_assoc,← pow_add]
  exact h _ _ hr
end Integral
end BerryTabor.Canonical.Transport
