module

public import BerryTabor.TransportPacket

@[expose] public section


/-!
# Pairing columns from independent canonical patches

One configuration point and two independent auxiliary coordinates suffice
for the exact pairing. The two shears, phases and action labels can differ.
The scales are kept outside the oscillatory integral.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Packet

open Cross Stationary MeasureTheory Filter Set Topology
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {X : Type} {L R : Set (E d)} {S T : Set X}
  {physical : E d × E d → X}
  (A : Packet physical L S) (B : Packet physical R T)

private def productWave (u : Params L R) (w : Triple d) : ℂ :=
  conj (Left.wave A.φ A.a u.1 (w.2.1,u.2.1.val) w.1) *
    Left.wave B.φ B.a u.1 (w.2.2,u.2.2.val) w.1

theorem characters (h X Y : ℝ) (α β : ℂ) :
    conj (α * Bilinear.oscillation h X) * (β * Bilinear.oscillation h Y) =
      (conj α * β) * Complex.exp
        ((Complex.I / h) * (((2 * Real.pi) * Y - (2 * Real.pi) * X : ℝ) : ℂ)) := by
  rw [map_mul,conjugate,mul_mul_mul_comm,← Left.character,Bilinear.oscillation]
  congr 2
  push_cast
  ring

private theorem productWave_eq (e : Split d) (u : Params L R) (v : E (d+(d+d))) :
    productWave A B u (e v) =
      amp e A.a B.a u v * Nonstationary.wave (fun z => B.rightPhase e u z - A.leftPhase e u z) u.1 v := by
  unfold productWave Left.wave amp Nonstationary.wave rightPhase leftPhase
  exact characters _ _ _ _ _

private theorem productWave_compact (u : Params L R) :
    HasCompactSupport (productWave A B u) := by
  let f (z : Input d × Input d) := (z.1.2.1,z.1.2.2.1,z.2.2.2.1)
  have hf : Continuous f := by unfold f; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact ((A.compact.prod B.compact).image hf) ?_
  rintro ⟨x,η,ξ⟩ hw
  change productWave A B u (x,η,ξ) ≠ 0 at hw
  unfold productWave Left.wave at hw
  have ha : A.a (u.1,x,η,u.2.1.val) ≠ 0 := by
    intro he
    exact (left_ne_zero_of_mul hw) (by simp [he])
  have hb : B.a (u.1,x,ξ,u.2.2.val) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hw)
  exact ⟨((u.1,x,η,u.2.1.val),u.1,x,ξ,u.2.2.val),
    ⟨subset_closure ha,subset_closure hb⟩,rfl⟩

private theorem productWave_integrable (u : Params L R) :
    Integrable (productWave A B u) (volume : Measure (E d × E d × E d)) := by
  have hc : Continuous (productWave A B u) := by
    have hp := A.smooth.continuous
    have hq := B.smooth.continuous
    have ha' := A.regular.continuous
    have hb' := B.regular.continuous
    unfold productWave Left.wave Bilinear.oscillation
    fun_prop
  have : IsFiniteMeasureOnCompacts (volume : Measure (E d)) := by infer_instance
  have : IsFiniteMeasureOnCompacts (volume : Measure (E d × E d)) := by infer_instance
  have : IsFiniteMeasureOnCompacts (volume : Measure (E d × E d × E d)) := by infer_instance
  apply hc.integrable_of_hasCompactSupport
  exact productWave_compact A B u

/-- Exact integral identity before the column normalization. -/
theorem raw_pair (e : Split d) (he : MeasurePreserving e volume volume)
    (u : Params L R) :
    inner ℂ ((A.mem u.1 u.2.1.val).toLp _) ((B.mem u.1 u.2.2.val).toLp _) =
      Nonstationary.osc volume (fun v => B.rightPhase e u v - A.leftPhase e u v) (amp e A.a B.a u) u.1 := by
  rw [L2.inner_def,Nonstationary.osc]
  simp_rw [← productWave_eq]
  rw [he.integral_comp e.toHomeomorph.measurableEmbedding (productWave A B u)]
  rw [show (volume : Measure (Triple d)) = volume.prod volume from rfl,
    integral_prod _ (productWave_integrable A B u)]
  apply integral_congr_ae
  filter_upwards [(A.mem u.1 u.2.1.val).coeFn_toLp,
    (B.mem u.1 u.2.2.val).coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply',emit,emit,← integral_conj]
  exact (integral_prod_mul
    (fun η => conj (Left.wave A.φ A.a u.1 (η,u.2.1.val) x))
    (fun ξ => Left.wave B.φ B.a u.1 (ξ,u.2.2.val) x)).symm

/-- Pairing of normalized columns for arbitrary phase patches. -/
theorem vector_pair (e : Split d) (he : MeasurePreserving e volume volume)
    (u : Params L R) :
    inner ℂ (A.col u.1 u.2.1.val) (B.col u.1 u.2.2.val) =
      (conj (columnScale d A.t u.1) * columnScale d B.t u.1) *
        Nonstationary.osc volume (fun v => B.rightPhase e u v - A.leftPhase e u v) (amp e A.a B.a u) u.1 := by
  rw [col,col,inner_smul_left,inner_smul_right,
    raw_pair A B e he u,← mul_assoc]

/-- Uniform in the two actions and in positive h. -/
theorem decay (hL : IsCompact L) (hR : IsCompact R) (hd : Disjoint S T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ I ∈ L, ∀ J ∈ R,
      ‖inner ℂ (A.col h I) (B.col h J)‖ ≤ C*h^N := by
  obtain ⟨C,hC,hc⟩ := (A.interaction B (split d) hL hR).uniform_decay hd (d+N)
  refine ⟨((Real.sqrt (A.t^d))⁻¹ * (Real.sqrt (B.t^d))⁻¹)*C,by positivity,?_⟩
  intro h hh I hI J hJ
  let u : Params L R := (h,⟨I,hI⟩,⟨J,hJ⟩)
  rw [show inner ℂ (A.col h I) (B.col h J) = _ from
    A.vector_pair B (split d) (split_volume d) u,norm_mul]
  refine (mul_le_mul_of_nonneg_left (hc u h hh) (norm_nonneg _)).trans ?_
  change ‖Cross.weight d A.t B.t h‖ * (C*h^(d+N)) ≤ _
  rw [pow_add,← Cross.scaling d A.pos B.pos hh]
  exact le_of_eq (by ring)
end BerryTabor.Canonical.Transport.Packet
