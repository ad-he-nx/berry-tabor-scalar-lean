module

public import BerryTabor.CalibrationAtlas
public import BerryTabor.ReadingLinkBase

@[expose] public section


/-! # The constant twist and common primitive in a measured product -/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Transport Transport.Integral
open Rare.Box (Label)
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} {C : Configurations D J}

theorem Choice.constantTwist (c : C.Choice) (k : Label d) :
    ConstantTwist c.offset (latticeMap d k) (c.lift.holonomy k : ℂ)⁻¹ := by
  intro h hh z
  exact eq_inv_of_mul_eq_one_left (c.cancel k hh ⟨z,rfl⟩)

variable {c : C.Choice} {S : C.Primitive} {i j : J} {a b : Cover D} {t s : ℝ}
    (L : Piece c S i a t) (R : Piece c S j b s) {F : E d → E d}

/-- Injectivity of a physical action-angle chart identifies the base
of two intersecting lifts. The rest is supplied by calibration. -/
theorem Piece.joined
    (same : ∀ x y : Cover D, projectBase x ∈ C.U i → projectBase y ∈ C.U j →
      F (C.q i x.val) = C.q j y.val →
      covector F (C.q i x.val) (C.p j y.val) = C.p i x.val →
      projectBase y = projectBase x)
    (compatible : ∀ x : Cover D, projectBase x ∈ C.U i → projectBase x ∈ C.U j →
      F (C.q i x.val) = C.q j x.val →
      Change (C.q i) (C.p i) (C.q j) (C.p j) x.val F) :
    Joined L.patch R.patch F c.offset S.S := by
  intro u hu v hv hq hp
  obtain ⟨x,hx,hi⟩ := L.inside u hu
  obtain ⟨y,hy,hj⟩ := R.inside v hv
  rw [hx,hy] at hq hp ⊢
  obtain ⟨k,rfl⟩ := projectBase_fiber (same x y hi hj hq hp)
  rw [projectBase_shift] at hj
  rw [(C.periodic j k x hj).1] at hq
  refine ⟨latticeMap d k,_,C.q j,C.p j,rfl,compatible _ hi hj hq,
    C.lifted_match hj k,?_,c.constantTwist k⟩
  change S.S (x.val + (latticeMap d k,0)) = S.S x.val
  rw [Prod.mk_add_mk,add_zero]
  exact S.periodic k _ _ x.property.2

end BerryTabor.Canonical.Calibration.Configurations
