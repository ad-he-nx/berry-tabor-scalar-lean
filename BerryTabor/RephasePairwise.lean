module

public import BerryTabor.RephaseJoin

@[expose] public section


/-!
# Global transfer for dominated principal profiles

The implication between nonzero sets is pointwise. No estimate on the
ratio is required. We cover the compact contact set, pass each piece
through the two orders of the double chirp integral, and divide once
more on the source graph. The single residual stays in the source site.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open scoped ContDiff
open Window.Column
variable {d n : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    {M X : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {tube : Set (E d) → Set X} (A : Sources C B tube)
    {g f : Angular.Angle d × E d → ℂ}
    {a : L.W.Column} {b : R.W.Column}

theorem shared_total (u : Fin n → R.W.Column)
    (hu : ∀ i, tsupport (u i).a ⊆ shared R L) :
    tsupport (total u).a ⊆ shared R L := (total_support u).trans (iUnion_subset hu)

theorem graph_total (u : Fin n → R.W.Column) (v : Fin n → L.W.Column)
    (h : ∀ i, commonTrace (u i) (v i)) : commonTrace (total u) (total v) := by
  intro x hx
  simp only [total_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i x hx

theorem remainder (r : R.W.Column) (hr : R.W.Room r)
    (hz : ∀ x ∈ R.chart.piece.source, r.a (R.location x) = 0) :
    ∃ t : R.W.Column, R.W.Room t ∧
      ∀ h : ℝ, 0 < h → ∀ I, inserted A R r h I = h • inserted A R t h I := by
  obtain ⟨t,ht,-,he⟩ := divide_within (C := r) (U := interior R.W.enlarge.U)
    (off_graph hz) (fun u hu => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hr u hu)))
  refine ⟨t,fun _ hu => mem_interior_iff_mem_nhds.mp (ht hu),fun h hh I => ?_⟩
  rw [inserted,he h hh I,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,
    ← RCLike.real_smul_eq_coe_smul]
  rfl

set_option maxHeartbeats 800000 in
theorem pairwise (ha : L.W.Room a) (hb : R.W.Room b)
    (ga : L.Profile a g) (gb : R.Profile b f) (nz : ∀ t, f t ≠ 0 → g t ≠ 0) :
    ∃ (v : L.W.Column) (r : R.W.Column), L.W.Room v ∧ R.W.Room r ∧ L.Profile v f ∧
      ∀ h : ℝ, 0 < h → ∀ I, c.sampled I h →
        inserted A R b h I = inserted A L v h I + h • inserted A R r h I := by
  obtain ⟨n,u,v,w,r,ht,hr,hz,he⟩ := finite_transfer A ha hb ga gb nz
  obtain ⟨t,ht',he'⟩ := remainder A r hr hz
  have hv : L.W.Room (total v) := total_room v fun i _ hu =>
    mem_interior_iff_mem_nhds.mp ((ht i).1 hu)
  have hw : R.W.Room (join t w) := join_room t w ht' fun i _ hu =>
    mem_interior_iff_mem_nhds.mp ((ht i).2.1 hu)
  have hgu : R.Profile (total u) f := by
    refine ⟨?_,gb.active⟩
    intro x hx
    change (total u).a (R.location x) = _
    rw [← gb.graph x hx]
    change _ = b.a (R.location x)
    rw [he,hz _ hx,zero_add,total_apply]
  have hgv := pass_profile (graph_total u v (fun i => (ht i).2.2.2.2.1))
    (shared_total u (fun i => (ht i).2.2.2.1)) (shared_total v (fun i => (ht i).2.2.1)) hgu
  refine ⟨total v,join t w,hv,hw,hgv,fun h hh I hs => ?_⟩
  have hsum : ∑ i, inserted A R (u i) h I =
      ∑ i, (inserted A L (v i) h I + h • inserted A R (w i) h I) :=
    Finset.sum_congr rfl fun i _ => (ht i).2.2.2.2.2.2 h hh I hs
  rw [join_eq he,join_inserted,join_inserted,total_inserted,hsum,he' _ hh,
    Finset.sum_add_distrib,smul_add,Finset.smul_sum]
  abel

end BerryTabor.Canonical.Transport.Rephase
