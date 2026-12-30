module

public import BerryTabor.RephaseDivide

@[expose] public section


/-!
# A calibrated column is transferred exactly up to h times a source column

All supports may be prescribed in advance. No change of the action or
the sampling lattice is required. The source correction is supported
where the two source amplitudes are supported.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open Rare.Box (Label)
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    (T : Connection L R) (B : Rephase.Base T.F (half T.F))
    {x : E d × E d} {U V : Set (Input d)}

def resident (L : Site c S) (A : L.W.Column) (X : Set (E d)) :=
  ∀ u ∈ tsupport A.a, u.2.1 ∈ X

structure Relay (U V : Set (Input d)) (A : R.W.Column) where
  left : L.W.Column
  right : R.W.Column
  error : R.W.Column
  left_support : tsupport left.a ⊆ U
  right_support : tsupport right.a ⊆ V
  error_support : tsupport error.a ⊆ V
  left_chart : resident L left B.e.source
  right_chart : resident R right B.e.target
  input_shared : tsupport A.a ⊆ shared R L
  left_shared : tsupport left.a ⊆ shared L R
  trace : commonTrace A left
  right_zero : ∀ y : Point d, right.a (0,y) = A.a (0,y)
  equality : sameColumn T B right left
  divide : ∀ h : ℝ, ∀ I, A.normalizedVector h I =
    right.normalizedVector h I + h • error.normalizedVector h I

theorem Relay.profile {T : Connection L R} {B : Rephase.Base T.F (half T.F)}
    {A : R.W.Column} (r : Relay T B U V A) {g : Angular.Angle d × E d → ℂ}
    (ha : R.Profile A g) : L.Profile r.left g :=
  pass_profile r.trace r.input_shared r.left_shared ha

theorem relay (hx : L.both R x) (hb : L.q x ∈ B.e.source)
    (hl : U ∈ 𝓝 (L.location x)) (hr : V ∈ 𝓝 (R.location x))
    (hl' : L.W.enlarge.U ∈ 𝓝 (L.location x)) (hr' : R.W.enlarge.U ∈ 𝓝 (R.location x)) :
    ∃ Z ∈ 𝓝 (R.location x), Z ⊆ V ∧
      ∀ A : R.W.Column, tsupport A.a ⊆ Z → Nonempty (Relay T B U V A) := by
  have hp : R.q x ∈ B.e.target := by
    have hh := B.e.map_source hb
    rwa [B.agrees hb,(T.change x hx).lifted.self_of_nhds.1] at hh
  have hL : {u : Input d | u.2.1 ∈ B.e.source} ∈ 𝓝 (L.location x) :=
    continuous_snd.fst.continuousAt (B.e.open_source.mem_nhds hb)
  have hR : {u : Input d | u.2.1 ∈ B.e.target} ∈ 𝓝 (R.location x) :=
    continuous_snd.fst.continuousAt (B.e.open_target.mem_nhds hp)
  obtain ⟨Z,hZ,hz,he⟩ := calibrated T B hx hb
    (inter_mem (inter_mem hl (shared_near hx)) hL)
    (inter_mem (inter_mem hr (shared_reverse hx)) hR) hl' hr'
  have hv := hz.trans (inter_subset_left.trans inter_subset_left)
  refine ⟨Z,hZ,hv,fun A hA => ?_⟩
  obtain ⟨M,N,hM,hN,hτ,h0,hh⟩ := he A hA
  obtain ⟨E,hE,hd⟩ := divide_vector A N h0
  have hn := hN.trans (inter_subset_left.trans inter_subset_left)
  exact ⟨⟨M,N,E,hM.trans (inter_subset_left.trans inter_subset_left),hn,
    hE.trans (union_subset (hA.trans hv) hn),fun _ h => (hM h).2,fun _ h => (hN h).2,
    fun _ h => (hz (hA h)).1.2,fun _ h => (hM h).1.2,hτ,h0,hh,hd⟩⟩

end BerryTabor.Canonical.Transport.Rephase
