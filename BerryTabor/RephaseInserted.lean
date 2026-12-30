module

public import BerryTabor.RephaseAmbient

@[expose] public section


/-!
# Exact division after transfer between inserted calibrated sites

The configuration changes, inverse branches, half densities and deck
multipliers are derived from the source atlas. The source and target
collars are arbitrary. A single time-independent transfer works for
every positive h and every sampled lattice point.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    {M X : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {tube : Set (E d) → Set X} (A : Sources C B tube)
    {x : E d × E d} {U V : Set (Input d)}

def Transfer (L R : Site c S) (U V : Set (Input d)) (b : R.W.Column)
    (a : L.W.Column) (r : R.W.Column) : Prop :=
  tsupport a.a ⊆ U ∧ tsupport r.a ⊆ V ∧ tsupport a.a ⊆ shared L R ∧
  tsupport b.a ⊆ shared R L ∧ commonTrace b a ∧
  (∀ g, R.Profile b g → L.Profile a g) ∧
  ∀ h : ℝ, 0 < h → ∀ I, c.sampled I h →
    inserted A R b h I = inserted A L a h I + h • inserted A R r h I

set_option maxHeartbeats 800000 in
theorem inserted_transfer (hx : L.both R x)
    (hl : U ∈ 𝓝 (L.location x)) (hr : V ∈ 𝓝 (R.location x))
    (hl' : L.W.enlarge.U ∈ 𝓝 (L.location x)) (hr' : R.W.enlarge.U ∈ 𝓝 (R.location x)) :
    ∃ Z ∈ 𝓝 (R.location x), Z ⊆ V ∧ ∀ b : R.W.Column, tsupport b.a ⊆ Z →
      ∃ (a : L.W.Column) (r : R.W.Column), Transfer A L R U V b a r := by
  let T := A.connection L R
  have hc := T.change _ hx
  obtain ⟨E,hE,_,_⟩ := density_chart T.smooth hc.regular.self_of_nhds univ_mem
  have hb : (A.read R.chart.i L.chart.i).f (R.q x) = L.q x := by
    have hu := (read_near A hx).self_of_nhds.2.2.1
    have he : (A.read L.chart.i R.chart.i).f (L.q x) = R.q x := hc.lifted.self_of_nhds.1
    rwa [he] at hu
  have h₁ : ∀ᶠ u in 𝓝 (L.location x), accurate A L.chart.i R.chart.i u.2.1 :=
    (continuous_snd.fst.continuousAt (x := L.location x)).eventually (read_near A hx)
  have h₂ : ∀ᶠ u in 𝓝 (R.location x), accurate A R.chart.i L.chart.i u.2.1 ∧
      (A.read R.chart.i L.chart.i).f u.2.1 ∈ E.e.source := by
    have hy : (A.read R.chart.i L.chart.i).f (R.q x) ∈ E.e.source := hb.symm ▸ hE
    have he := (A.read R.chart.i L.chart.i).smooth.continuous.continuousAt.eventually
      (E.e.open_source.eventually_mem hy)
    exact (continuous_snd.fst.continuousAt (x := R.location x)).eventually
      ((read_reverse A hx).and he)
  obtain ⟨Z,hZ,hz,he⟩ := relay T E hx hE (inter_mem hl h₁) (inter_mem hr h₂) hl' hr'
  refine ⟨Z,hZ,hz.trans inter_subset_left,fun b hb => ?_⟩
  obtain ⟨P⟩ := he b hb
  refine ⟨P.left,P.error,P.left_support.trans inter_subset_left,
    P.error_support.trans inter_subset_left,P.left_shared,P.input_shared,P.trace,
    fun _ => P.profile,fun h hh I hi => ?_⟩
  have hm := ambient_eq A E (a := P.left) (b := P.right)
    (fun u hu => ⟨(P.left_support hu).2,P.left_chart u hu⟩)
    (fun _ hu => (P.right_support hu).2) P.equality hh hi
  rw [hm,inserted,P.divide,map_add,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,
    ← RCLike.real_smul_eq_coe_smul]
  rfl

end BerryTabor.Canonical.Transport.Rephase
