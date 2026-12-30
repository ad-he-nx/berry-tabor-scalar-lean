module

public import BerryTabor.ConcentrationHarmonicDiff

@[expose] public section


/-!
# Mixed derivatives of smooth periodic functions

Smoothness is imposed on the ordinary Euclidean lift. Angular derivatives
are taken by translating the base point on the torus. All mixed partials
share the original compact action support.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Regular (f : X → Angle d → Y) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : X × Point d => f p.1 (project p.2))
  compact : ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ t, f x t = 0

def action (f : X → Angle d → Y) (x : X) (t : Angle d) :=
  fderiv ℝ (fun y => f y t) x

def angle (f : X → Angle d → Y) (x : X) (t : Angle d) :=
  fderiv ℝ (fun y => f x (t + project y)) 0

namespace Regular

variable {f : X → Angle d → Y}

theorem continuous (hf : Regular f) : Continuous (Function.uncurry f) := by
    have hq : IsQuotientMap (Prod.map (id : X → X) (project (d := d))) :=
      ((show IsOpenMap (id : X → X) from fun s hs => by rwa [image_id]).prodMap
        (project_open d)).isQuotientMap
        (continuous_id.prodMap (project_continuous d))
        (Function.surjective_id.prodMap (project_surjective d))
    exact hq.continuous_iff.mpr hf.smooth.continuous

theorem action_smooth (hf : Regular f) (t : Angle d) : ContDiff ℝ ∞ (fun x => f x t) := by
  obtain ⟨y,rfl⟩ := project_surjective d t
  exact hf.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem angle_smooth (hf : Regular f) (x : X) : ContDiff ℝ ∞ (f x ∘ project) :=
  hf.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem angular (hf : Regular f) (x : X) : Continuous (f x) :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

theorem action_reg (hf : Regular f) : Regular (action f) := by
  constructor
  · exact ContDiff.fderiv
      (f := fun p : X × Point d => fun x => f x (project p.2)) (g := Prod.fst)
      (hf.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
      contDiff_fst (by simp)
  obtain ⟨K,hK,hv⟩ := hf.compact
  refine ⟨K,hK,fun x hx t => ?_⟩
  have he : (fun y => f y t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hv y hy t
  rw [action,he.fderiv_eq,fderiv_const_apply]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem angle_eq (x : X) :
    angle f x ∘ project = fderiv ℝ (f x ∘ project) := by
  funext y
  have he : (fun z => f x (project y + project z)) =
      (fun z => (f x ∘ project) (y+z)) := by
    funext z
    rw [Function.comp_apply,project_add]
  rw [Function.comp_apply,angle,he,fderiv_comp_add_left,add_zero]

theorem derivative (hf : Regular f) : Regular (angle f) := by
  constructor
  · change ContDiff ℝ ∞ fun p : X × Point d => (angle f p.1 ∘ project) p.2
    simp_rw [angle_eq]
    exact ContDiff.fderiv
      (f := fun p : X × Point d => f p.1 ∘ project) (g := Prod.snd)
      (hf.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd (by simp)
  obtain ⟨K,hK,hv⟩ := hf.compact
  refine ⟨K,hK,fun x hx t => ?_⟩
  simp only [angle,hv x hx,fderiv_const_apply]

theorem bound (hf : Regular f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, ‖f x t‖ ≤ C := by
  obtain ⟨K,hK,hv⟩ := hf.compact
  obtain ⟨C,hC⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x t => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC (x,t) ⟨hx,mem_univ t⟩).trans (le_max_left _ _)
  rw [hv x hx,norm_zero]
  exact le_max_right _ _

theorem angular_bound (hf : Regular f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖iteratedFDeriv ℝ n (f x ∘ project) y‖ ≤ C := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hf.bound
    refine ⟨C,hC,fun x y => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hb x (project y)
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih hf.derivative
    refine ⟨C,hC,fun x y => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,← angle_eq]
    exact hb x y

theorem avg_bound [NormedSpace ℂ Y] (hf : Regular f) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (k : lattice d), ‖avg (f x) k‖ * (1+‖k‖)^N ≤ C := by
  obtain ⟨C,hC,hb⟩ := hf.angular_bound N
  obtain ⟨D,hD,hd⟩ := hf.bound
  refine ⟨max D (C * factor d ^ N) * 2^N,
    mul_nonneg (hD.trans (le_max_left _ _)) (by positivity),fun x k => ?_⟩
  exact avg_decay (hf.angular x) (hf.angle_smooth x) hC (hb x)
    (fun y => hd x (project y)) k

end Regular
end BerryTabor.Toroidal.Angular
