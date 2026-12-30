module

public import BerryTabor.RephaseSiteTransfer

@[expose] public section


/-!
# A change of chart preserves the entire principal profile

Amplitudes are localized in mixed coordinates before transfer. This
also controls the graph values outside the common angular region.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    {x : E d × E d} {k : Label d}

theorem shifted_location (hk : x + (latticeMap d k,0) ∈ R.chart.piece.source) :
    R.location (x + (latticeMap d k,0)) = R.location x := by
  simp only [Site.location,focus,project,(R.periodic hk).1,(R.periodic hk).2,
    Prod.snd_add,add_zero]

theorem shifted_projection (hk : x + (latticeMap d k,0) ∈ R.chart.piece.source) :
    R.proj (x + (latticeMap d k,0)) = R.proj x :=
  congrArg (fun u : Input d => u.2.2) (shifted_location hk)

theorem both_reverse (hx : x ∈ L.chart.piece.source)
    (hk : x + (latticeMap d k,0) ∈ R.chart.piece.source) :
    R.both L (x + (latticeMap d k,0)) := by
  refine ⟨hk,-k,?_⟩
  simpa only [map_neg,add_assoc,Prod.mk_add_mk,add_neg_cancel,add_zero,show ((0:E d),(0:E d)) = (0:E d × E d) from rfl] using hx

def shared (L R : Site c S) : Set (Input d) := {u | L.both R (L.G.z u.2.2)}

theorem shared_near (hx : L.both R x) : shared L R ∈ 𝓝 (L.location x) := by
  have he := (L.G.good _ (L.inverse hx.1).1).1.1.continuousAt.tendsto
  rw [(L.inverse hx.1).2] at he
  have ht : Tendsto (fun u : Input d => L.G.z u.2.2)
      (𝓝 (L.location x)) (𝓝 x) :=
    he.comp (continuous_snd.snd.continuousAt (x := L.location x)).tendsto
  exact ht ((L.both_open R).mem_nhds hx)

theorem shared_reverse (hx : L.both R x) : shared R L ∈ 𝓝 (R.location x) := by
  have he := shared_near (both_reverse hx.1 hx.2.choose_spec)
  rwa [shifted_location hx.2.choose_spec] at he

variable {A : R.W.Column} {B : L.W.Column} {g : Angular.Angle d × E d → ℂ}

theorem profile_shift (hA : R.Profile A g) (hx : x ∈ L.chart.piece.source)
    (hk : x + (latticeMap d k,0) ∈ R.chart.piece.source) :
    A.a (R.location x) = R.factor (R.proj x) * g (down x) := by
  have he : A.a (R.location (x + (latticeMap d k,0))) =
      R.factor (R.proj (x + (latticeMap d k,0))) * g (down (x + (latticeMap d k,0))) :=
    hA.graph _ hk
  rwa [shifted_location hk,shifted_projection hk,
    (down_eq (L.inside hx) (R.inside hk)).mpr ⟨_,rfl⟩] at he

theorem pass_profile (h : commonTrace A B)
    (ha : tsupport A.a ⊆ shared R L) (hb : tsupport B.a ⊆ shared L R)
    (hA : R.Profile A g) : L.Profile B g where
  graph y hy := by
    change B.a (L.location y) = _
    by_cases hm : L.both R y
    · have hk := hm.2.choose_spec
      have hn := factor_ne hk
      rw [shifted_projection hk] at hn
      apply mul_left_cancel₀ hn
      rw [h _ hm,profile_shift hA hy hk]
      ring
    have hz : B.a (L.location y) = 0 := by
      by_contra hn
      have hl : L.both R (L.G.z (L.proj y)) := hb (subset_closure hn)
      exact hm (by rwa [(L.inverse hy).2] at hl)
    have hv : g (down y) = 0 := by
      by_contra hn
      exact hm ⟨hy,hA.active y (L.inside hy) hn⟩
    rw [hz,hv,mul_zero]
  active y hy hne := by
    obtain ⟨j,hj⟩ := hA.active y hy hne
    let z := y + (latticeMap d j,0)
    have he : down z = down y := (down_eq hy (R.inside hj)).mpr ⟨j,rfl⟩
    have hn : A.a (R.location z) ≠ 0 := by
      change A.a (0,R.q z,R.proj z) ≠ 0
      rw [hA.graph z hj,he]
      exact mul_ne_zero (factor_ne hj) hne
    have hh : R.both L (R.G.z (R.proj z)) := ha (subset_closure hn)
    rw [(R.inverse hj).2] at hh
    obtain ⟨l,hl⟩ := hh.2
    exact ⟨j+l,by simpa only [z,map_add,add_assoc,Prod.mk_add_mk,add_zero] using hl⟩

end BerryTabor.Canonical.Transport.Rephase
