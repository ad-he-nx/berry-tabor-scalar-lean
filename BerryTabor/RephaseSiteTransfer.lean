module

public import BerryTabor.RephaseCalibrated

@[expose] public section


/-!
# Exact transfer of a calibrated column on the sampled action lattice

The change of chart can be nonlinear, the shears can differ, and the two
sites can meet over different lifts of the angle. The resulting trace
identity is stated directly in terms of the two calibrated site factors.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    (T : Connection L R)

def commonTrace (A : R.W.Column) (B : L.W.Column) : Prop :=
  ∀ y, L.both R y →
    R.factor (R.proj y) * B.a (L.location y) = L.factor (L.proj y) * A.a (R.location y)

def sameColumn (B : Rephase.Base T.F (half T.F)) (A : R.W.Column) (M : L.W.Column) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ J, c.sampled J h → ∀ z ∈ B.e.source,
    columnScale d L.t h * state L.G.S L.t M.a h J z =
      half T.F z * (columnScale d R.t h * state R.G.S R.t A.a h J (T.F z))

theorem lifted_inverse {x y : E d × E d} (hx : L.both R x) (hy : L.both R y) :
    (T.pair x hx).lifted.z (R.proj y) = y := by
  change R.G.z (R.proj y) - (latticeMap d hx.2.choose,0) = y
  rw [same_shift hx hy,(R.right_inverse hy.2.choose_spec).2,add_sub_cancel_right]

variable {x : E d × E d} {U V : Set (Input d)}

set_option maxHeartbeats 800000 in
theorem calibrated (B : Rephase.Base T.F (half T.F)) (hx : L.both R x)
    (hb : L.q x ∈ B.e.source)
    (hl : U ∈ 𝓝 (L.location x)) (hr : V ∈ 𝓝 (R.location x))
    (hl' : L.W.enlarge.U ∈ 𝓝 (L.location x)) (hr' : R.W.enlarge.U ∈ 𝓝 (R.location x)) :
    ∃ Z ∈ 𝓝 (R.location x), Z ⊆ V ∧ ∀ A : R.W.Column, tsupport A.a ⊆ Z →
      ∃ (M : L.W.Column) (N : R.W.Column),
        tsupport M.a ⊆ U ∧ tsupport N.a ⊆ V ∧ commonTrace A M ∧
        (∀ y : Point d, N.a (0,y) = A.a (0,y)) ∧ sameColumn T B N M := by
  let P := T.pair x hx
  let z := (c.lift.holonomy hx.2.choose : ℂ)⁻¹
  obtain ⟨Z,hZ,hz,he⟩ := normalized P.left P.lifted B P.change hb P.overlap.smooth
    P.overlap.smooth' P.overlap.agree (inter_mem hl hl') (inter_mem hr hr')
  refine ⟨Z,hZ,hz.trans inter_subset_left,fun A hA => ?_⟩
  obtain ⟨f,g,h₁,h₂,h₃,h₄,h₅,h₆,hτ,h0,hv⟩ := he A.a A.smooth A.compact hA
  obtain ⟨hf,hk,hi⟩ := rescale_properties z h₁ h₂
  let M : L.W.Column := ⟨_,hf,hk,hi.trans (h₃.trans inter_subset_right)⟩
  let N : R.W.Column := ⟨g,h₄,h₅,h₆.trans inter_subset_right⟩
  refine ⟨M,N,hi.trans (h₃.trans inter_subset_left),h₆.trans inter_subset_left,?_,h0,?_⟩
  · intro y hy
    have hu : f (L.location y) =
        factor L.q L.p R.q R.p T.F R.t L.t (half T.F) y * A.a (R.location y) :=
      hτ y (L.inverse hy.1).2 (lifted_inverse T hx hy)
    have hc := calibrated_factor T hy
    rw [← same_shift hx hy] at hc
    change R.factor (R.proj y) * (z * f (L.location y)) = _
    rw [hu,← hc]
    unfold z
    ring
  intro h hh J hj u hu
  have he' : columnScale d L.t h * state L.G.S L.t f h J u =
      half T.F u * (columnScale d R.t h *
        state (PhaseBridge.adjusted R.G.S (latticeMap d hx.2.choose) 0) R.t g h J (T.F u)) :=
    hv h hh J u hu
  change columnScale d L.t h * state L.G.S L.t (rescale z f) h J u =
    half T.F u * (columnScale d R.t h * state R.G.S R.t g h J (T.F u))
  rw [rescale_state,adjusted_state R.G.S _ _ hx.2.choose hh hj,mul_left_comm,he']
  unfold z
  ring

end BerryTabor.Canonical.Transport.Rephase
