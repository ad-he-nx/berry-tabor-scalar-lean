module

public import BerryTabor.TransverseExpansion
public import BerryTabor.PhaseBridgePush

@[expose] public section


/-! # A mixed stationary integral between different configuration charts -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (Parameter oscillation residual local_pull)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def point (Q P : E d × E d → E d) (s : ℝ) (v : E d × E d) : E d × E d :=
  center q Q P s (G.z (project q p t a + v))

include H in
theorem point_smooth :
    ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (point G Q P s) v := by
  have hi : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_id (X := E d × E d))).continuousAt (x := 0) |>.tendsto
  filter_upwards [hi.eventually (section_smooth G H)] with v hv
  exact hv.comp v (contDiffAt_const.add contDiffAt_id)

theorem point_zero (Q P : E d × E d → E d) (s : ℝ) : point G Q P s 0 = center q Q P s a := by
  rw [point,add_zero,G.source.self_of_nhds]

def rebase (Q P : E d × E d → E d) (s : ℝ) (x : Parameter d Z × E (d+d)) : Parameter d Z × (E d × E d) :=
  (x.1, point G Q P s x.1.1 + Bilinear.split d x.2)

def retract (Q P : E d × E d → E d) (s : ℝ) (x : Parameter d Z × (E d × E d)) : Parameter d Z × E (d+d) :=
  (x.1, (Bilinear.split d).symm (x.2 - point G Q P s x.1.1))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem rebase_left (Q P : E d × E d → E d) (s : ℝ) :
    Function.LeftInverse (retract G (Z := Z) Q P s) (rebase G Q P s) := by
  intro x
  simp [retract,rebase]

include H in
theorem rebase_smooth :
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (rebase G (Z := Z) Q P s) x := by
  have hi : Tendsto (fun x : Parameter d Z × E (d+d) => x.1.1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto
  filter_upwards [hi.eventually (point_smooth G H)] with x hx
  exact contDiffAt_fst.prodMk ((hx.comp x contDiffAt_fst.fst).add
    ((Bilinear.split d).contDiff.contDiffAt.comp x contDiffAt_snd))

omit [NormedSpace ℝ Z] in
include H in
theorem retract_continuous :
    ContinuousAt (retract G (Z := Z) Q P s) (rebase G Q P s 0) := by
  have hp := (point_smooth G H).self_of_nhds.continuousAt
  have hj : ContinuousAt (fun x : Parameter d Z × (E d × E d) => x.1.1) (rebase G Q P s 0) :=
    (continuous_fst.comp continuous_fst).continuousAt
  exact continuousAt_fst.prodMk_nhds ((Bilinear.split d).symm.continuous.continuousAt.comp
    (continuousAt_snd.sub (hp.comp (f := fun x : Parameter d Z × (E d × E d) => x.1.1) (x := rebase G Q P s 0) hj)))

def physical (A : E d × E d → ℂ) (v : E d × E d) (I : E d) (h : ℝ) : ℂ :=
  let u := project q p t a + v
  ∫ b : E d × E d, A b * oscillation h
    (phase H.S s (F b.1,b.2,u.2) - phase G.S t (b.1,u.1,I))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem rebase_integral (A : Parameter d Z × (E d × E d) → ℂ)
    (u : Parameter d Z) (I : E d) (h : ℝ) :
    integral G H F (Bilinear.split d) (Morse.slice (A ∘ rebase G Q P s) u) u.1 I h =
      physical G H F (Morse.slice A u) u.1 I h := by
  let v := project q p t a + u.1
  let f (b : E d × E d) := A (u,b) * oscillation h
    (phase H.S s (F b.1,b.2,v.2) - phase G.S t (b.1,v.1,I))
  let c := point G Q P s u.1
  change (∫ w, f (c + Bilinear.split d w)) = ∫ b, f b
  have hh := integral_add_left_eq_self (μ := volume) (fun z => f (Bilinear.split d z))
    ((Bilinear.split d).symm c)
  simp only [map_add,ContinuousLinearEquiv.apply_symm_apply] at hh
  rw [hh]
  exact (Bilinear.split_volume d).integral_comp
    (Bilinear.split d).toHomeomorph.measurableEmbedding f

end BerryTabor.Canonical.Transport
