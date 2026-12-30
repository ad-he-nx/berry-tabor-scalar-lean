module

public import BerryTabor.RephaseContact

@[expose] public section


/-! # Finite simultaneous rephasing on the contact set -/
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
    {g f : Angular.Angle d × E d → ℂ}
    {a : L.W.Column} {b : R.W.Column}

set_option maxHeartbeats 800000 in
theorem finite_transfer (ha : L.W.Room a) (hb : R.W.Room b)
    (ga : L.Profile a g) (gb : R.Profile b f) (nz : ∀ t, f t ≠ 0 → g t ≠ 0) :
    ∃ (n : ℕ) (u : Fin n → R.W.Column) (v : Fin n → L.W.Column)
      (w : Fin n → R.W.Column) (r : R.W.Column),
      (∀ i, Transfer A L R (interior L.W.enlarge.U) (interior R.W.enlarge.U)
        (u i) (v i) (w i)) ∧ R.W.Room r ∧
      (∀ x ∈ R.chart.piece.source, r.a (R.location x) = 0) ∧
      ∀ p, b.a p = r.a p + ∑ i, (u i).a p := by
  let K := contact L R a b
  have hcover (s : K) :
      ∃ Z ∈ 𝓝 s.val, ∀ F : R.W.Column, tsupport F.a ⊆ Z →
        ∃ v w, Transfer A L R (interior L.W.enlarge.U) (interior R.W.enlarge.U) F v w := by
    obtain ⟨x,hx,he,hl,hr⟩ := contact_at s.property
    rw [he]
    obtain ⟨Z,hZ,-,hv⟩ := inserted_transfer A hx
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (ha _ hl)))
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hb _ hr)))
      (ha _ hl) (hb _ hr)
    exact ⟨Z,hZ,hv⟩
  choose Z hZ hE using hcover
  classical
  let O (s : Input d) := if h : s ∈ K then Z ⟨s,h⟩ else univ
  have eO (s : Input d) (hs : s ∈ K) : O s = Z ⟨s,hs⟩ := dite_eq_left hs
  have ho : ∀ s ∈ K, O s ∈ 𝓝 s := fun s hs => by rw [eO s hs]; exact hZ ⟨s,hs⟩
  obtain ⟨n,y,F,r,hy,hF,hr,hz,he⟩ := split_column b (contact_compact L R a b).isClosed ho
  choose v w hv using fun i => hE ⟨y i,hy i⟩ (F i) (by rw [← eO _ (hy i)]; exact hF i)
  refine ⟨n,F,v,w,r,hv,fun p hp => hb p (hr hp),?_,he⟩
  intro x hx
  by_contra hn
  exact (hz _ hn).2 (active_contact ga gb nz hx (hz _ hn).1)

end BerryTabor.Canonical.Transport.Rephase
