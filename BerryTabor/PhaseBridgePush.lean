module

public import BerryTabor.PhaseBridgeWave
public import BerryTabor.BilinearSplit

@[expose] public section


/-! # Return to physical integration coordinates by a moving translation -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pull a smooth amplitude back through a change that is only smooth near
the origin. No global regularity outside the chosen compact patch is used. -/
theorem local_pull {T : X → Y} {R : Y → X} (h : Function.LeftInverse R T)
    (ht : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ T x) (hr : ContinuousAt R (T 0))
    {D : Set X} (hd : D ∈ 𝓝 0) :
    ∃ B ∈ 𝓝 (T 0), ∀ A : Y → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
      HasCompactSupport (A ∘ T) ∧ tsupport (A ∘ T) ⊆ D ∧ ContDiff ℝ ∞ (A ∘ T) := by
  obtain ⟨K,hK,hkd,hkc⟩ := LocallyCompactSpace.local_compact_nhds 0 _ (inter_mem hd ht)
  have he : Tendsto R (𝓝 (T 0)) (𝓝 0) := by
    simpa only [h 0] using hr.tendsto
  refine ⟨R ⁻¹' K,he hK,fun A ha hA => ?_⟩
  have hs : Function.support (A ∘ T) ⊆ K := by
    intro x hx
    have hh : R (T x) ∈ K := ha (subset_closure (show T x ∈ Function.support A from hx))
    rwa [h x] at hh
  have hz : tsupport (A ∘ T) ⊆ K := closure_minimal hs hkc.isClosed
  refine ⟨HasCompactSupport.of_support_subset_isCompact hkc hs,
    hz.trans (hkd.trans inter_subset_left),contDiff_iff_contDiffAt.mpr ?_⟩
  intro x
  by_cases hx : x ∈ tsupport (A ∘ T)
  · exact hA.contDiffAt.comp x (hkd (hz hx)).2
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hx)

end

variable {d : ℕ} {q p : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Parameter (d : ℕ) (Z : Type) := (E d × E d) × Z

def point (s : ℝ) (v : E d × E d) : E d × E d :=
  center q p s (G.z (project q p t a + v))

theorem point_smooth (s : ℝ) :
    ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (point G s) v := by
  have hi : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_id (X := E d × E d))).continuousAt (x := 0) |>.tendsto
  filter_upwards [hi.eventually (center_smooth G s)] with v hv
  exact hv.comp v (contDiffAt_const.add contDiffAt_id)

theorem point_zero (s : ℝ) : point G s 0 = center q p s a := by
  rw [point,add_zero,G.source.self_of_nhds]

def rebase (s : ℝ) (x : Parameter d Z × E (d+d)) : Parameter d Z × (E d × E d) :=
  (x.1, point G s x.1.1 + Bilinear.split d x.2)

def retract (s : ℝ) (x : Parameter d Z × (E d × E d)) : Parameter d Z × E (d+d) :=
  (x.1, (Bilinear.split d).symm (x.2 - point G s x.1.1))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem rebase_left (s : ℝ) :
    Function.LeftInverse (retract G (Z := Z) s) (rebase G s) := by
  intro x
  simp [retract,rebase]

theorem rebase_smooth (s : ℝ) :
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (rebase G (Z := Z) s) x := by
  have hi : Tendsto (fun x : Parameter d Z × E (d+d) => x.1.1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto
  filter_upwards [hi.eventually (point_smooth G s)] with x hx
  exact contDiffAt_fst.prodMk ((hx.comp x contDiffAt_fst.fst).add
    ((Bilinear.split d).contDiff.contDiffAt.comp x contDiffAt_snd))

omit [NormedSpace ℝ Z] in
theorem retract_continuous (s : ℝ) :
    ContinuousAt (retract G (Z := Z) s) (rebase G s 0) := by
  have hp := (point_smooth G s).self_of_nhds.continuousAt
  have hj : ContinuousAt (fun x : Parameter d Z × (E d × E d) => x.1.1) (rebase G s 0) :=
    (continuous_fst.comp continuous_fst).continuousAt
  exact continuousAt_fst.prodMk_nhds ((Bilinear.split d).symm.continuous.continuousAt.comp
    (continuousAt_snd.sub (hp.comp (f := fun x : Parameter d Z × (E d × E d) => x.1.1) (x := rebase G s 0) hj)))

def physical (A : E d × E d → ℂ) (v : E d × E d) (I : E d) (h : ℝ) : ℂ :=
  let u := project q p t a + v
  ∫ b : E d × E d, A b * oscillation h
    (phase H.S s (b.1,b.2,u.2) - phase G.S t (b.1,u.1,I))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem rebase_integral (A : Parameter d Z × (E d × E d) → ℂ)
    (u : Parameter d Z) (I : E d) (h : ℝ) :
    integral G H (Bilinear.split d) (Morse.slice (A ∘ rebase G s) u) u.1 I h =
      physical G H (Morse.slice A u) u.1 I h := by
  let v := project q p t a + u.1
  let f (b : E d × E d) := A (u,b) * oscillation h
    (phase H.S s (b.1,b.2,v.2) - phase G.S t (b.1,v.1,I))
  let c := point G s u.1
  change (∫ w, f (c + Bilinear.split d w)) = ∫ b, f b
  have hh := integral_add_left_eq_self (μ := volume) (fun z => f (Bilinear.split d z))
    ((Bilinear.split d).symm c)
  simp only [map_add,ContinuousLinearEquiv.apply_symm_apply] at hh
  rw [hh]
  exact (Bilinear.split_volume d).integral_comp
    (Bilinear.split d).toHomeomorph.measurableEmbedding f

end BerryTabor.Canonical.PhaseBridge
