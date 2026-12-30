module

public import BerryTabor.CalibrationLift
public import BerryTabor.ChangeSignatureFourth
public import BerryTabor.ChangeSignatureConstant

@[expose] public section


/-!
# The angular quotient and local configuration charts

A configuration map is used only on the inverse image of its chart
domain in the torus times the action set. In particular no chart is
required to contain an entire angle fibre.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration
open Filter Topology Set Stationary IntegralActions Toroidal Maslov
open Transport Transport.Inertia Maslov.Geometry
open Rare.Box (Label)

variable {d : ℕ} {D : Set (E d)}

abbrev Base (D : Set (E d)) := ↥((univ : Set (Angular.Angle d)) ×ˢ D)

def projectBase (x : Cover D) : Base D :=
  ⟨(Angular.project (coord d x.val.1),x.val.2),mem_univ _,x.property.2⟩

theorem projectBase_continuous : Continuous (projectBase (D := D)) := by
  apply Continuous.subtype_mk
  exact ((Angular.project_continuous d).comp ((coord d).continuous.comp
    continuous_subtype_val.fst)).prodMk continuous_subtype_val.snd

theorem projectBase_open (ho : IsOpen D) : IsOpenMap (projectBase (D := D)) := by
  let h := ((Angular.project_open d).comp (coord d).toHomeomorph.isOpenMap).prodMap
    (show IsOpenMap (id : E d → E d) from fun s hs => by rwa [image_id])
  apply IsOpenMap.subtype_mk
  exact h.comp ((isOpen_univ.prod ho).isOpenMap_subtype_val)

theorem projectBase_surjective : Function.Surjective (projectBase (D := D)) := by
  intro y
  obtain ⟨u,hu⟩ := Angular.project_surjective d y.val.1
  refine ⟨⟨((coord d).symm u,y.val.2),mem_univ _,y.property.2⟩,Subtype.ext ?_⟩
  refine Prod.ext ?_ rfl
  change Angular.project (coord d ((coord d).symm u)) = _
  rwa [ContinuousLinearEquiv.apply_symm_apply]

theorem projectBase_shift (k : Label d) (x : Cover D) :
    projectBase (shift k x) = projectBase x := by
  apply Subtype.ext
  change (Angular.project (coord d (x.val.1 + (integerAction d k : E d))),x.val.2 + 0) =
    (Angular.project (coord d x.val.1),x.val.2)
  rw [map_add,integerAction_coord,Angular.project_add,add_zero]
  have hz : Angular.project (fun i => (k i : ℝ)) = 0 := by
    funext i
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k i,by simp [zsmul_eq_mul]⟩
  rw [hz,add_zero]

theorem projectBase_fiber {x y : Cover D} (he : projectBase y = projectBase x) :
    ∃ k : Label d, y = shift k x := by
  obtain ⟨k,hk⟩ := angle_deck (x := y.val.1) (y := x.val.1)
    (congrArg (fun z : Base D => z.val.1) he)
  refine ⟨k,Subtype.ext (Prod.ext hk ?_)⟩
  change y.val.2 = x.val.2 + 0
  rw [add_zero]
  exact congrArg (fun z : Base D => z.val.2) he

structure Configurations (D : Set (E d)) (J : Type*) where
  opened : IsOpen D
  U : J → Set (Base D)
  domain : ∀ i, IsOpen (U i)
  covers : ∀ y, ∃ i, y ∈ U i
  q : J → E d × E d → E d
  p : J → E d × E d → E d
  canonical : ∀ i (x : Cover D), projectBase x ∈ U i → CanonicalAt (q i) (p i) x.val
  periodic : ∀ i k (x : Cover D), projectBase x ∈ U i →
    q i (shift k x).val = q i x.val ∧ p i (shift k x).val = p i x.val
  change : ∀ i j (x : Cover D), projectBase x ∈ U i → projectBase x ∈ U j →
    ∃ F, Change (q i) (p i) (q j) (p j) x.val F

end BerryTabor.Canonical.Calibration
