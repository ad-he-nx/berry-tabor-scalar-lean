module

public import BerryTabor.ChangeSignatureRays

@[expose] public section


/-!
# Restriction of the Hessian to the two planes

Differentiate the exact stationary equations along actual angle curves.
The nonlinear second derivative of the configuration change never has
to be inverted.
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {F : V → V}
    (G : Generator q p a t) (H : Generator Q P a s)

def field (q p : V × V → V) (a : V × V) (F : V → V) (S : V × V → ℝ) (s t : ℝ) :=
  transverse F S s t (project q p t a)

def curvature (q p Q P : V × V → V) (a : V × V) (F : V → V)
    (S : V × V → ℝ) (s t : ℝ) :=
  fderiv ℝ (fderiv ℝ (field q p a F S s t)) (center q Q P s a)

theorem slice_good (hf : Change q p Q P a F) :
    ∀ᶠ u in 𝓝 (0 : V), GeneratedAt Q P s H.z H.S (foot Q P s a u,a.2) ∧
      H.z (foot Q P s a u,a.2) = angle a u ∧ Related q p Q P F (angle a u) := by
  have ha := (angle_diff a).continuousAt.tendsto
  rw [angle_zero] at ha
  have hb := ((canonical H).derivative s).continuousAt.tendsto
  filter_upwards [ha.eventually H.source,ha.eventually hf.lifted,
    ha.eventually (hb.eventually H.target)] with u hu hv hw
  have he : (foot Q P s a u,a.2) = project Q P s (angle a u) :=
    Prod.ext rfl (by simp [project,angle])
  rw [he]
  exact ⟨hw,hu,hv⟩

theorem eq_vertical (hf : Change q p Q P a F) (t : ℝ) :
    ∀ᶠ u in 𝓝 (0 : V), ∀ x v : V,
    fderiv ℝ (field q p a F H.S s t) (x,foot Q P s a u) (0,v) =
      s⁻¹ * ⟪F x - Q (angle a u),v⟫ := by
  filter_upwards [slice_good H hf] with u hu x v
  have hr : Related q p Q P F (H.z (foot Q P s a u,a.2)) := by rw [hu.2.1]; exact hu.2.2
  have he := vertical hf.smooth hu.1 H.pos.ne' hr t x (project q p t a).1 v
  rw [hu.2.1,hu.2.2.1] at he
  exact he

include G in
theorem eq_horizontal (hf : Change q p Q P a F) :
    ∀ᶠ u in 𝓝 (0 : V), ∀ v : V,
    fderiv ℝ (field q p a F H.S s t) (q (angle a u),foot Q P s a u) (v,0) =
      t⁻¹ * ⟪foot q p t a u - (project q p t a).1,v⟫ := by
  filter_upwards [slice_good H hf] with u hu v
  have hr : Related q p Q P F (H.z (foot Q P s a u,a.2)) := by rw [hu.2.1]; exact hu.2.2
  have he := horizontal hf.smooth hu.1 H.pos.ne' G.pos.ne' hr (project q p t a).1 v
  rw [hu.2.1] at he
  exact he

theorem field_smooth (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) (t : ℝ) :
    ContDiff ℝ ∞ (field q p a F H.S s t) :=
  joint_smooth hf.smooth hs s t _ _

include G in
theorem graph_axis (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) (b r : V) :
    curvature q p Q P a F H.S s t (graph q Q P s a b) (r,0) =
      t⁻¹ * ⟪axisAt q p t a b,r⟫ := by
  apply along (field_smooth H hf hs t)
    ((axis_diff (canonical G).1).prodMk (foot_diff (canonical H) s)) _
    ((foot_diff (canonical G) t).sub_const (project q p t a).1) (r,0) r _ b
  · simp [foot,angle_zero,project,center]
  exact (eq_horizontal G H hf).mono (fun _ hu => hu r)

include G in
theorem graph_perp (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) (b r : V) :
    curvature q p Q P a F H.S s t (graph q Q P s a b) (0,r) = 0 := by
  have he := along (field_smooth H hf hs t)
    ((axis_diff (canonical G).1).prodMk (foot_diff (canonical H) s))
    (show _ = center q Q P s a by simp [foot,angle_zero,project,center])
    (hasFDerivAt_const (𝕜 := ℝ) (0:V) (0:V)) (0,r) r (c := s⁻¹)
    ((eq_vertical H hf t).and (slice_good H hf) |>.mono (fun u hu => by
      change fderiv ℝ _ (q (angle a u),foot Q P s a u) (0,r) = _
      rw [hu.1,hu.2.2.2.1,sub_self])) b
  simpa only [zero_apply,inner_zero_left,mul_zero] using! he

theorem vertical_axis (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) (t : ℝ) (b r : V) :
    curvature q p Q P a F H.S s t (upright Q P s a b) (0,r) =
      -(s⁻¹ * ⟪axis Q a b,r⟫) := by
  have he := along (field_smooth H hf hs t)
    ((hasFDerivAt_const (q a) (0:V)).prodMk (foot_diff (canonical H) s))
    (show _ = center q Q P s a by simp [foot,angle_zero,project,center])
    ((hasFDerivAt_const (F (q a)) (0:V)).sub (axis_diff (canonical H).1)) (0,r) r (c := s⁻¹)
    ((eq_vertical H hf t).mono (fun _ hu => hu (q a) r)) b
  simpa only [neg_apply,sub_apply,zero_apply,zero_sub,inner_neg_left,mul_neg] using! he

end BerryTabor.Canonical.Transport.Inertia
