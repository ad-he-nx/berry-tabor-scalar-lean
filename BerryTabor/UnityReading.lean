module

public import BerryTabor.UnityStationary

@[expose] public section


/-!
# An angular reading with the calibrated lattice factor

The lift is fixed by the meeting of the original source pieces.
The diagonal of its pulled amplitude is evaluation on the common
angular graph, with the constant inverse holonomy.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
namespace Connection
variable (T : Connection L R)

variable {x : E d × E d} (hx : L.both R x)

def twist (k : Label d) (c : C.Choice) := (c.lift.holonomy k : ℂ)⁻¹

def reading (hx : L.both R x) : Reading c.offset T.φ (L.point R x) where
  U := (T.pair x hx).overlap
  centered := by
    change encode (L.proj x) (L.point R x) = (0,Transport.center L.q R.q R.p R.t x)
    refine Prod.ext ?_ rfl
    change ((L.proj x - L.proj x),(0:ℝ),x.2 - x.2) = 0
    rw [sub_self,sub_self]
    rfl
  factor := fun _ => twist hx.2.choose c
  smooth := contDiff_const
  agrees := Eventually.of_forall (fun u hu =>
    translated_wave L.G R.G (F := T.F) (c.constantTwist hx.2.choose) u hu)

def units (L R : Site c S) : ℂ := conj (L.unit:ℂ) * (R.unit:ℂ)

theorem cancellation :
    units L R * ((T.reading hx).U.phaseCorrection:ℂ) * twist hx.2.choose c = 1 := by
  let P := T.pair x hx
  let z := c.common P.x
  have he : units L R = P.overlap.multiplier z * (c.lift.holonomy hx.2.choose:ℂ) :=
    P.weight_identity
  change units L R * (P.overlap.phaseCorrection:ℂ) * (c.lift.holonomy hx.2.choose:ℂ)⁻¹ = 1
  rw [he,mul_right_comm _ (c.lift.holonomy hx.2.choose:ℂ),P.overlap.multiplier_cancel,one_mul,
    mul_inv_cancel₀ (Circle.coe_ne_zero _)]

theorem encode_point (y : E d × E d) :
    encode (L.proj x) (L.point R y) = (T.reading hx).U.diagonalInput y := rfl

theorem pull_point (a : Arena d → ℂ) (y : E d × E d) :
    (T.reading hx).pull a ((T.reading hx).U.diagonalInput y) =
      a (L.point R y) * twist hx.2.choose c := by
  rw [← T.encode_point hx y]
  change (a * (T.reading hx).factor) (unpack (L.proj x) (encode (L.proj x) (L.point R y))) = _
  rw [unpack_encode]
  rfl

theorem pull_inside {a : Arena d → ℂ} (ha : HasCompactSupport a)
    (hi : ∀ u ∈ tsupport a, encode (L.proj x) u ∈ (T.reading hx).U.principalRegion) :
    tsupport ((T.reading hx).pull a) ⊆ (T.reading hx).U.principalRegion := by
  have hh : tsupport ((T.reading hx).pull a) ⊆ encode (L.proj x) '' tsupport a := by
    apply closure_minimal _ (ha.image (encode_continuous _)).isClosed
    intro u hu
    exact ⟨unpack (L.proj x) u,subset_closure (left_ne_zero_of_mul (show
      a (unpack (L.proj x) u) * (T.reading hx).factor (unpack (L.proj x) u) ≠ 0 from hu)),
      encode_unpack _ _⟩
  rintro v hv
  obtain ⟨u,hu,rfl⟩ := hh hv
  exact hi u hu

end Connection
end BerryTabor.Canonical.Unity
