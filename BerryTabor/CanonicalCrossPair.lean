module

public import BerryTabor.CanonicalCross

@[expose] public section


/-!
# Pairing columns from independent canonical patches

One configuration point and two independent auxiliary coordinates suffice
for the exact pairing. The two shears, phases and action labels can differ.
The scales are kept outside the oscillatory integral.
-/
noncomputable section
namespace BerryTabor.Canonical.Cross

open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {L R : Set (E d)} {S T : E d × E d → ℝ} {a b : Input d → ℂ}

private def productWave (S T : E d × E d → ℝ) (a b : Input d → ℂ) (t s : ℝ)
    (u : Params L R) (w : Triple d) : ℂ :=
  conj (Left.wave (phase S t) a u.1 (w.2.1,u.2.1.val) w.1) *
    Left.wave (phase T s) b u.1 (w.2.2,u.2.2.val) w.1

private theorem characters (h X Y : ℝ) (α β : ℂ) :
    conj (α * Bilinear.oscillation h X) * (β * Bilinear.oscillation h Y) =
      (conj α * β) * Complex.exp
        ((Complex.I / h) * (((2 * Real.pi) * Y - (2 * Real.pi) * X : ℝ) : ℂ)) := by
  rw [map_mul,conjugate,mul_mul_mul_comm,← Left.character,Bilinear.oscillation]
  congr 2
  push_cast
  ring

private theorem productWave_eq (e : Split d) (S T : E d × E d → ℝ) (a b : Input d → ℂ)
    (t s : ℝ) (u : Params L R) (v : E (d+(d+d))) :
    productWave S T a b t s u (e v) =
      amp e a b u v * Nonstationary.wave (fun z => right e T s u z - left e S t u z) u.1 v := by
  unfold productWave Left.wave amp Nonstationary.wave right left
  exact characters _ _ _ _ _

private theorem productWave_compact (S T : E d × E d → ℝ)
    (ka : HasCompactSupport a) (kb : HasCompactSupport b) (t s : ℝ) (u : Params L R) :
    HasCompactSupport (productWave S T a b t s u) := by
  let f (z : Input d × Input d) := (z.1.2.1,z.1.2.2.1,z.2.2.2.1)
  have hf : Continuous f := by unfold f; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact ((ka.prod kb).image hf) ?_
  rintro ⟨x,η,ξ⟩ hw
  change productWave S T a b t s u (x,η,ξ) ≠ 0 at hw
  unfold productWave Left.wave at hw
  have ha : a (u.1,x,η,u.2.1.val) ≠ 0 := by
    intro he
    exact (left_ne_zero_of_mul hw) (by simp [he])
  have hb : b (u.1,x,ξ,u.2.2.val) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hw)
  exact ⟨((u.1,x,η,u.2.1.val),u.1,x,ξ,u.2.2.val),
    ⟨subset_closure ha,subset_closure hb⟩,rfl⟩

private theorem productWave_integrable (hS : ContDiff ℝ ∞ S) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b) (t s : ℝ) (u : Params L R) :
    Integrable (productWave S T a b t s u) (volume : Measure (E d × E d × E d)) := by
  have hc : Continuous (productWave S T a b t s u) := by
    have hp := (smooth_phase hS t).continuous
    have hq := (smooth_phase hT s).continuous
    have ha' := ha.continuous
    have hb' := hb.continuous
    unfold productWave Left.wave Bilinear.oscillation
    fun_prop
  have : IsFiniteMeasureOnCompacts (volume : Measure (E d)) := by infer_instance
  have : IsFiniteMeasureOnCompacts (volume : Measure (E d × E d)) := by infer_instance
  have : IsFiniteMeasureOnCompacts (volume : Measure (E d × E d × E d)) := by infer_instance
  apply hc.integrable_of_hasCompactSupport
  exact productWave_compact S T ka kb t s u

/-- Exact integral identity before the column normalization. -/
theorem raw_pair (e : Split d) (he : MeasurePreserving e volume volume)
    (hS : ContDiff ℝ ∞ S) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b) (t s : ℝ) (u : Params L R) :
    inner ℂ (rawVector hS ha ka t u.1 u.2.1.val) (rawVector hT hb kb s u.1 u.2.2.val) =
      Nonstationary.osc volume (fun v => right e T s u v - left e S t u v) (amp e a b u) u.1 := by
  rw [L2.inner_def,Nonstationary.osc]
  simp_rw [← productWave_eq]
  rw [he.integral_comp e.toHomeomorph.measurableEmbedding (productWave S T a b t s u)]
  rw [show (volume : Measure (Triple d)) = volume.prod volume from rfl,
    integral_prod _ (productWave_integrable hS hT ha ka hb kb t s u)]
  apply integral_congr_ae
  filter_upwards [(state_mem hS ha ka t u.1 u.2.1.val).coeFn_toLp,
    (state_mem hT hb kb s u.1 u.2.2.val).coeFn_toLp] with x hx hy
  rw [rawVector,rawVector,hx,hy,RCLike.inner_apply',state,state,← integral_conj]
  exact (integral_prod_mul
    (fun η => conj (Left.wave (phase S t) a u.1 (η,u.2.1.val) x))
    (fun ξ => Left.wave (phase T s) b u.1 (ξ,u.2.2.val) x)).symm

/-- Pairing of normalized columns for arbitrary phase patches. -/
theorem vector_pair (e : Split d) (he : MeasurePreserving e volume volume)
    (hS : ContDiff ℝ ∞ S) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b) (t s : ℝ) (u : Params L R) :
    inner ℂ (vector hS ha ka t u.1 u.2.1.val) (vector hT hb kb s u.1 u.2.2.val) =
      (conj (columnScale d t u.1) * columnScale d s u.1) *
        Nonstationary.osc volume (fun v => right e T s u v - left e S t u v) (amp e a b u) u.1 := by
  rw [vector,vector,inner_smul_left,inner_smul_right,
    raw_pair e he hS hT ha ka hb kb t s u,← mul_assoc]

end BerryTabor.Canonical.Cross
