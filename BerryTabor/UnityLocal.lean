module

public import BerryTabor.UnityTrace

@[expose] public section


/-!
# Exact trace of a localized term

The mixed-amplitude support is restricted before applying stationary
phase. The identity on the common graph then holds everywhere, with
zero extension across the complement of the intersection.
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

def Recognized (a : Arena d → ℂ) : Prop :=
  ∃ f : Term d, (∀ y, f.result.b (diagPoint y) = T.trace a y) ∧
    ∀ h : ℝ, 0 < h → ∀ z w : Label d,
      Integral.matrix c.offset T.φ a h z w = f.U.contribution f.A h
        (Polar.actionPoint c.offset h (z+w)) (Polar.actionPoint c.offset h z)

set_option maxHeartbeats 600000 in
theorem localize {x : E d × E d} (hx : L.both R x) :
    ∃ V ∈ 𝓝 (L.point R x), ∀ a : Arena d → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      tsupport a ⊆ V → T.Recognized a := by
  let Q := T.reading hx
  obtain ⟨X,hX,m,hm,hformula⟩ := Q.U.principal
  let V := {u : Arena d | u ∈ Q.region ∧ encode (L.proj x) u ∈ Q.U.principalRegion ∧
    L.read u ∈ X ∧ L.both R (L.read u)}
  have hV : V ∈ 𝓝 (L.point R x) := by
    have hu := Q.U.principal_near
    rw [← Q.centered] at hu
    have he := (encode_continuous (L.proj x)).continuousAt (x := L.point R x)
    have ht := L.read_continuous (u := L.point R x) (L.inverse hx.1).1
    rw [ContinuousAt,L.read_point R x hx.1] at ht
    have hx' : X ∩ {y | L.both R y} ∈ 𝓝 x := inter_mem hX ((L.both_open R).mem_nhds hx)
    exact inter_mem Q.near (inter_mem (he.preimage_mem_nhds hu) (ht hx'))
  refine ⟨V,hV,fun a ha hk hi => ?_⟩
  have hr : tsupport a ⊆ Q.region := fun _ h => (hi h).1
  have hp := T.pull_inside hx hk (fun u hu => (hi hu).2.1)
  have hs : ContDiff ℝ ∞ (Q.pull a) := (ha.mul Q.smooth).comp (unpack_smooth _)
  let f := Q.term ha hk hr
  refine ⟨f,?_,fun h hh z w => Q.evaluation T.smooth_phase ha hk hr hh z w⟩
  obtain ⟨ht,hz⟩ := hformula (Q.pull a) hs hp
  intro y
  by_cases hy : y ∈ X
  · have hh : L.read (L.point R y) = y := (hm y hy).1
    exact (ht y hy).trans (T.trace_inside hx a _ (hm y hy).2 hh (fun _ h => (hi h).2.2.2))
  exact (hz y hy).trans (T.trace_outside (fun _ h => (hi h).2.2.1) hy).symm

end Connection
end BerryTabor.Canonical.Unity
