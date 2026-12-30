module

public import BerryTabor.RephaseSplit
public import BerryTabor.DivisionSum

@[expose] public section


/-!
# Compact contact set for a dominated profile

The set consists of source graph points above the common projection of
two compact amplitude supports. It includes their boundary zeros.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    {x : E d × E d} {g f : Angular.Angle d × E d → ℂ}
    {a : L.W.Column} {b : R.W.Column}

def contact (L R : Site c S) (a : L.W.Column) (b : R.W.Column) :=
  R.location '' (footprint R b ∩ down ⁻¹' shadow L a)

theorem contact_compact (L R : Site c S) (a : L.W.Column) (b : R.W.Column) :
    IsCompact (contact L R a b) := by
  have hh := (footprint_compact R b).inter_right
    ((shadow_compact L a).isClosed.preimage down_continuous)
  exact hh.image_of_continuousOn fun _ hu => (R.location_continuous hu.1.1).continuousWithinAt

theorem contact_at {u : Input d} (hu : u ∈ contact L R a b) :
    ∃ x, L.both R x ∧ u = R.location x ∧ L.location x ∈ tsupport a.a ∧
      R.location x ∈ tsupport b.a := by
  obtain ⟨y,⟨hy,⟨x,hx,he⟩⟩,rfl⟩ := hu
  obtain ⟨k,rfl⟩ := (down_eq (L.inside hx.1) (R.inside hy.1)).mp he.symm
  exact ⟨x,⟨hx.1,k,hy.1⟩,shifted_location hy.1,hx.2,(shifted_location hy.1) ▸ hy.2⟩

theorem active_contact (ha : L.Profile a g) (hb : R.Profile b f)
    (hn : ∀ t, f t ≠ 0 → g t ≠ 0)
    (hx : x ∈ R.chart.piece.source) (hv : b.a (R.location x) ≠ 0) :
    R.location x ∈ contact L R a b := by
  have hf : f (down x) ≠ 0 := by
    intro hz
    apply hv
    change b.a (0,R.q x,R.proj x) = _
    rw [hb.graph x hx,hz,mul_zero]
  exact ⟨x,⟨⟨hx,subset_closure hv⟩,shadow_active ha (R.inside hx) (hn _ hf)⟩,rfl⟩

theorem off_graph {r : R.W.Column}
    (hz : ∀ x ∈ R.chart.piece.source, r.a (R.location x) = 0) :
    ∀ I y, r.onGraph I y = 0 := by
  intro I y
  by_cases hy : (y,I) ∈ R.G.D
  · have hh := hz _ ⟨_,hy,rfl⟩
    change r.a (0,R.q (R.G.z (y,I)),R.proj (R.G.z (y,I))) = 0 at hh
    rw [R.proj_z _ hy] at hh
    simpa only [Window.Column.onGraph,dite_eq_left hy] using hh
  simp [Window.Column.onGraph,hy]

end BerryTabor.Canonical.Transport.Rephase
