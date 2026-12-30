module

public import BerryTabor.ChangeSignatureGauge
public import BerryTabor.ChangeSignatureConstant

@[expose] public section


/-!
# Local chart factors on the angle cover

A reference configuration on the cover fixes one lift. Any other
configuration only needs to be defined near the current point. Its
phase factor is locally constant and transforms under the winding
character of the reference. All choices of reference shear agree.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov Maslov.Geometry
open Rare.Box (Label)
open scoped ContDiff

variable {d : ℕ} {a : E d × E d} {s t : ℝ} {q p Q P Q' P' : E d × E d → E d}
    {δ : E d} {F : E d → E d}

theorem phase_match (h : PhaseBridge.Match Q P Q' P' a δ) (s : ℝ) :
    phaseAt Q' P' s (a+(δ,0)) = phaseAt Q P s a := by
  have hq := h.position.fderiv_eq (𝕜 := ℝ)
  have hp := h.momentum.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hq hp
  unfold phaseAt projectionIndex contact axisAt axis
  simp only [← hq,← hp]

variable {D : Set (E d)} (C : Geometry D q p) (f : C.Branch) {x : Cover D}

include C in
theorem available (x : Cover D) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Generator q p x.val t) := by
  have hu := (isOpen_univ.prod C.opened).mem_nhds x.property
  exact generators (Filter.eventually_of_mem hu fun y hy => C.canonical ⟨y,hy⟩)

def reference (x : Cover D) : Circle :=
  gauge (Classical.choice (available C x).exists.choose_spec) (f.arg x)

theorem reference_eq (G : Generator q p x.val t) :
    reference C f x = gauge G (f.arg x) :=
  gauge_independent _ G _

def chartWeight (Q P : E d × E d → E d) (s : ℝ) (x : Cover D) :=
  corrected (reference C f x) Q P s x.val

theorem chartWeight_ref (G : Generator q p x.val t) :
    chartWeight C f q p t x = unitWeight G (f.arg x) := by
  rw [chartWeight,reference_eq C f G,calibrated_value G G]

theorem reference_shift (k : Label d) (x : Cover D) :
    reference C f (shift k x) = reference C f x * f.holonomy k := by
  obtain ⟨u,⟨G⟩,⟨R⟩⟩ := ((available C x).and (available C (shift k x))).exists
  have he : phaseAt q p u (shift k x).val = phaseAt q p u x.val :=
    phase_match (C.matchAt k x) _
  rw [reference_eq C f G,reference_eq C f R,gauge,gauge,C.transfer f G k R,he]
  ac_rfl

theorem chartWeight_shift (k : Label d) (s : ℝ)
    (h : PhaseBridge.Match Q P Q' P' x.val (latticeMap d k)) :
    chartWeight C f Q' P' s (shift k x) = chartWeight C f Q P s x * f.holonomy k := by
  have he : phaseAt Q' P' s (shift k x).val = phaseAt Q P s x.val := phase_match h _
  rw [chartWeight,chartWeight,corrected,corrected,he,reference_shift]
  ac_rfl

theorem chartWeight_near (H : Generator Q P x.val s) (hf : Change q p Q P x.val F) :
    ∀ᶠ y in 𝓝 x, chartWeight C f Q P s y = chartWeight C f Q P s x := by
  obtain ⟨u,⟨G⟩⟩ := (available C x).exists
  obtain ⟨S,hS,h⟩ := H.extend
  let R : Generator Q P x.val s := ⟨H.pos,H.z,S,H.source,h⟩
  have hc := (continuous_subtype_val (p := fun y => y ∈ Set.univ ×ˢ D)).continuousAt (x := x)
  filter_upwards [hc.eventually (phase_near G R (Bilinear.split d) hf hS),
    hc.eventually (recenter_near G),C.constant_near f G] with y he hL hu
  obtain ⟨L,_,_⟩ := hL
  rw [chartWeight,chartWeight,reference_eq C f L,reference_eq C f G,
    corrected,corrected,gauge,gauge,hu L,mul_assoc,mul_assoc,he]

end BerryTabor.Canonical.Transport.Inertia
