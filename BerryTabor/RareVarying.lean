module

public import BerryTabor.RareCubeData
public import BerryTabor.CubeLocal

@[expose] public section


/-!
# Smooth backgrounds with arbitrary smooth dependence on the scale

We regard the scale itself as one extra compact parameter for the
principal tiling. Both the frozen scale and every redraw approach the same
base point. Uniform continuity on the action cube controls the levels and
their longitudinal derivatives together. No rate of approach is needed.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Cube
open Probe Rare.Box

/-- Smoothness in all variables implies joint continuity of all the
derivatives in the second variable. -/
theorem joint_of_smooth {X E F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → E → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) : Joint f := by
  intro k
  induction k generalizing F with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp hf.continuous
  | succ k ih =>
    have hc : ContDiff ℝ ∞ (Function.uncurry (fun z : X × E => f z.1)) :=
      hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    have hd : ContDiff ℝ ∞ (Function.uncurry fun t => fderiv ℝ (f t)) :=
      hc.fderiv contDiff_snd (by simp)
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.comp (ih hd)

theorem Joint.reparam {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E → F} (hf : Joint f) {g : Y → X} (hg : Continuous g) :
    Joint fun y => f (g y) := fun k =>
  (hf k).comp ((hg.comp continuous_fst).prodMk continuous_snd)

namespace Varying

abbrev Time := ↥(Icc (0 : ℝ) 1)
abbrev State (d : ℕ) := Draw d × Time

variable {d n : ℕ}

def clip := projIcc (0 : ℝ) 1 zero_le_one

lemma clip_zero : (clip 0).val = 0 := by
  rw [clip,projIcc_of_mem _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]

lemma clip_eq : ∀ᶠ h : ℝ in 𝓝[>] 0, (clip h).val = h := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (hh' : h < 1)
  rw [clip,projIcc_of_mem _ (show h ∈ Icc 0 1 from ⟨hh.le,hh'.le⟩)]

lemma clip_limit : Tendsto clip (𝓝[>] 0) (𝓝 (clip 0)) :=
  continuous_projIcc.continuousWithinAt

def path (h : ℝ) (ξ : Draw d) (v : Choices d h) : State d := (redraw h ξ v, clip h)

lemma path_continuous (h : ℝ) (ξ : Draw d) : Continuous (path h ξ) :=
  (continuous_redraw h ξ).prodMk continuous_const

lemma path_eventually (ξ : Draw d) {p : State d → Prop} (hp : ∀ᶠ z in 𝓝 (ξ,clip 0), p z) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v, p (path h ξ v) := by
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp hp
  filter_upwards [redraw_eventually ξ (show ∀ᶠ z in 𝓝 ξ, z ∈ U from hU),
    clip_limit.eventually hV] with h hh hv
  exact fun v => hs ⟨hh v,hv⟩

variable (H : ℝ → Point d → ℝ) (N : ℕ)

def proposal (z : State d) := proposed (H z.2.val) N z.1

lemma slices (hs : ContDiff ℝ ∞ (Function.uncurry H)) (t : ℝ) : ContDiff ℝ ∞ (H t) :=
  hs.comp (contDiff_const.prodMk contDiff_id)

lemma smooth (hs : ContDiff ℝ ∞ (Function.uncurry H)) (z : State d) :
    ContDiff ℝ ∞ (proposal H N z) := Cube.smooth _ _ (slices H hs _) _

lemma joint (hs : ContDiff ℝ ∞ (Function.uncurry H)) : Joint (proposal H N) := by
  have hp : Joint (fun ξ => ((atlas d).probe N ξ).val) := by
    have he : proposed (fun _ : Point d => 0) N = fun ξ => ((atlas d).probe N ξ).val := by
      ext ξ x
      simp [proposed]
    rw [← he]
    exact Cube.joint _ _ contDiff_const
  have hh : Joint (fun z : State d => H z.2.val) :=
    (joint_of_smooth hs).reparam (continuous_subtype_val.comp continuous_snd)
  exact hh.add (hp.reparam continuous_fst) (fun _ => slices H hs _) (fun z =>
    ((atlas d).probe N z.1).smooth)

section Error

variable (f : State d → Point d → ℝ) (ξ : Draw d)

def values (h : ℝ) : Set ℝ :=
  {u | ∃ (x : Point d) (v : Choices d h), x ∈ core 0 1 ∧
    u = |f (path h ξ v) x - f (ξ,clip 0) x|}

def bound (h : ℝ) := sSup (values f ξ h)

lemma values_nonempty (h : ℝ) : (values f ξ h).Nonempty :=
  ⟨_,0,fun _ => zeroVector d,⟨le_rfl,fun _ => le_add_of_nonneg_right zero_le_one⟩,rfl⟩

lemma values_bdd (hf : Continuous (Function.uncurry f)) (h : ℝ) : BddAbove (values f ξ h) := by
  have hc : IsCompact ((univ : Set (State d)) ×ˢ core (0 : Point d) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨K+K, ?_⟩
  rintro _ ⟨x,v,hx,rfl⟩
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (hK (path h ξ v,x) ⟨mem_univ _,hx⟩)
    (hK ((ξ,clip 0),x) ⟨mem_univ _,hx⟩))

lemma le_bound (hf : Continuous (Function.uncurry f)) (h : ℝ) (x : Point d)
    (hx : x ∈ core 0 1) (v : Choices d h) :
    |f (path h ξ v) x - f (ξ,clip 0) x| ≤ bound f ξ h :=
  le_csSup (values_bdd f ξ hf h) ⟨x,v,hx,rfl⟩

lemma bound_nonneg (hf : Continuous (Function.uncurry f)) (h : ℝ) : 0 ≤ bound f ξ h :=
  (abs_nonneg _).trans (le_bound f ξ hf h 0
    ⟨le_rfl,fun _ => le_add_of_nonneg_right zero_le_one⟩ (fun _ => zeroVector d))

theorem bound_limit (hf : Continuous (Function.uncurry f)) :
    Tendsto (bound f ξ) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let z₀ : State d := (ξ,clip 0)
  let A := {w : State d × Point d | |f w.1 w.2 - f z₀ w.2| < ε/2}
  have ho : IsOpen A := isOpen_lt
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hs : ({z₀} : Set (State d)) ×ˢ core (0 : Point d) 1 ⊆ A := by
    rintro ⟨z,x⟩ ⟨hz,_⟩
    change z = z₀ at hz
    subst z
    simpa [A] using half_pos hε
  obtain ⟨U,V,hU,_,hsU,hsV,hu⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  have hn : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds (hsU (mem_singleton _))
  filter_upwards [path_eventually ξ hn] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (bound_nonneg f ξ hf h)]
  refine lt_of_le_of_lt (b := ε/2) (csSup_le (values_nonempty f ξ h) ?_) (half_lt_self hε)
  rintro _ ⟨x,v,hx,rfl⟩
  exact (show |f (path h ξ v) x - f z₀ x| < ε/2 from
    hu (a := (path h ξ v,x)) ⟨hh v,hsV hx⟩).le

end Error

open Rare.Box.UnitGrid (Q I point active Ready lo side Valid principalTiling)

variable (H : ℝ → Point (n+2) → ℝ) (N : ℕ) (G : Principal (n+2) (State (n+2)))
    (ξ : Draw (n+2)) {h : ℝ} (t : Valid (weight (n+2) N) G.D h) (u : Shift (n+2))

def frozen (h : ℝ) (ξ : Draw (n+2)) : State (n+2) := (frozenDraw h ξ,clip h)

lemma frozen_limit : Tendsto (fun h => frozen h ξ) (𝓝[>] 0) (𝓝 (ξ,clip 0)) :=
  (frozen_tendsto ξ).prodMk_nhds clip_limit

abbrev tiling := principalTiling G (weight_pos (n+2) N) (frozen h ξ) t u

include t in
lemma local_redraw
    (hf : G.F (frozen h ξ) = proposed (H h) N (frozenDraw h ξ))
    (hr : ∀ v, G.F (path h ξ v) = proposed (H h) N (redraw h ξ v))
    (q : Q (n+2) h) (x : Point (n+2)) (hx : x ∈ core (lo q) (side h))
    (v : Choices (n+2) h) :
    G.F (path h ξ v) x = G.F (frozen h ξ) x +
      Rare.Scale.A (weight (n+2) N) h * (chart (n+2)).affine q.val.2 (v q) x := by
  rw [hf, hr, on_core (H h) N t.toReady (redraw h ξ v) q hx, rest_redraw, redraw_apply]
  rfl

private theorem eq_of_level (M : Rare.Model)
    (level : ∀ q, M.I → M.U q → ℝ)
    (hm : ∀ q i, Measurable (level q i)) (he : level = M.level) :
    { M with level := level, measurable := hm } = M := by
  subst level
  rfl

lemma realized_eq (hf : G.F (frozen h ξ) = proposed (H h) N (frozenDraw h ξ)) :
    (exposure (H h) N h u).realized ξ = (tiling N G ξ t u).model := by
  refine eq_of_level (tiling N G ξ t u).model ((exposure (H h) N h u).realized ξ).level
    ((exposure (H h) N h u).realized ξ).measurable ?_
  funext q i v
  refine Eq.trans ?_ (UnitGrid.model_level G (weight_pos (n+2) N) (frozen h ξ) t u q i v).symm
  rw [hf]
  rfl

def data (he : G.F =ᶠ[𝓝 (ξ,clip 0)] proposal H N) (s : ℝ → Shift (n+2)) :
    FullFamily (fun h => (exposure (H h) N h (s h)).realized ξ) (G.profile (ξ,clip 0)) n where
  c := G.constants (weight_pos (n+2) N)
  s := G.sliceBounds
  δ := bound G.F ξ
  η := bound (fun z => partial₀ (G.F z)) ξ
  d := UnitGrid.loss (n+2)
  change := bound_limit G.F ξ G.continuous
  derivative := bound_limit (fun z => partial₀ (G.F z)) ξ G.partial_cont
  removed := UnitGrid.loss_tendsto _
  tilings := by
    filter_upwards [UnitGrid.eventually_valid (weight_pos (n+2) N) G.D,
      (frozen_limit ξ).eventually he, path_eventually ξ he, clip_eq] with h ht hf hr hh
    have hf' : G.F (frozen h ξ) = proposed (H h) N (frozenDraw h ξ) := by
      exact hf.trans (by simp only [proposal,frozen,hh])
    have hr' (v) : G.F (path h ξ v) = proposed (H h) N (redraw h ξ v) := by
      exact (hr v).trans (by simp only [proposal,path,hh])
    have hl := local_redraw H N G ξ ht hf' hr'
    have hδ := le_bound G.F ξ G.continuous h
    have hη := le_bound (fun z => partial₀ (G.F z)) ξ G.partial_cont h
    refine ⟨bound_nonneg G.F ξ G.continuous h,
      bound_nonneg (fun z => partial₀ (G.F z)) ξ G.partial_cont h,
      tiling N G ξ ht (s h), realized_eq H N G ξ ht (s h) hf',?_,?_⟩
    · exact UnitGrid.full G (weight_pos (n+2) N) (frozen h ξ) ht (s h) (ξ,clip 0)
        (path_continuous h ξ) hδ hη hl
    · exact UnitGrid.covers G (weight_pos (n+2) N) (frozen h ξ) ht (s h) (ξ,clip 0)
        (path_continuous h ξ) hδ hη hl

end Varying

/-- The density uses the limiting background. Each finite experiment uses
the actual smooth background at that scale. Both statements are
simultaneous over all shift paths. -/
theorem varying_data {n : ℕ} (H : ℝ → Point (n+2) → ℝ) (N : ℕ)
    (hs : ContDiff ℝ ∞ (Function.uncurry H)) (ξ : Draw (n+2))
    (hp : Increasing (proposed (H 0) N ξ)) :
    ∃ r : Profile, (volume.restrict (core 0 1)).map (proposed (H 0) N ξ) =
      volume.withDensity (fun x => ENNReal.ofReal (r.r x)) ∧
      ∀ s : ℝ → Shift (n+2),
        Nonempty (FullFamily (fun h => (exposure (H h) N h (s h)).realized ξ) r n) := by
  let z : Varying.State (n+2) := (ξ,Varying.clip 0)
  have he : Varying.proposal H N z = proposed (H 0) N ξ := by
    simp only [Varying.proposal,z,Varying.clip_zero]
  obtain ⟨G,hG⟩ := local_principal (Varying.smooth H N hs) (Varying.joint H N hs)
    (show Increasing (Varying.proposal H N z) by rw [he]; exact hp)
  refine ⟨G.profile z, ?_, fun s => ⟨Varying.data H N G ξ hG s⟩⟩
  rw [← he, ← hG.eq_of_nhds]
  exact G.target z

end BerryTabor.Cube
