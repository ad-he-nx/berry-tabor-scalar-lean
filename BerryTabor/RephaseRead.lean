module

public import BerryTabor.RephaseOpen

@[expose] public section


/-!
# Chart weights on a full physical neighborhood

The source data give the half-density identity on the charted
cotangent region. Its projection is open, so the two readings agree
on a neighborhood in physical space. In each direction the two
Jacobian weights multiply to one.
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
    {i j : ι} {x : Cover D}

def accurate (i j : ι) (u : E d) : Prop :=
  (A.read i i).c u = 1 ∧ (A.read i j).c u = half (A.read i j).f u ∧
  (A.read j i).f ((A.read i j).f u) = u ∧
  (A.read i j).c u * half (A.read j i).f ((A.read i j).f u) = 1

theorem accurate_near (hi : projectBase x ∈ C.U i) (hj : projectBase x ∈ C.U j) :
    ∀ᶠ u in 𝓝 (C.q i x.val), accurate A i j u := by
  have he : ∀ᶠ u in 𝓝 (C.q i x.val),
      (A.read i i).c u = 1 ∧ (A.read i j).c u = half (A.read i j).f u ∧
      (A.read j i).f ((A.read i j).f u) = u := by
    apply projected (C.canonical_near hi)
    filter_upwards [C.domain_near hi,C.domain_near hj] with y hy hy'
    obtain ⟨h,hh⟩ := hy
    obtain ⟨_,hh'⟩ := hy'
    let z : Cover D := ⟨y,h⟩
    exact ⟨A.left_unit (x := z) hh,A.half _ _ z hh hh',
      by rw [show (A.read i j).f (C.q i y) = C.q j y from A.agrees _ _ z hh hh']
         exact A.agrees _ _ z hh' hh⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with u hu
  obtain ⟨h₁,h₂,h₃⟩ := hu.self_of_nhds
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [h₂]
  exact half_inverse (A.read i j).smooth (A.read j i).smooth (hu.mono fun _ h => h.2.2)

theorem read_near {y : E d × E d} (hy : L.both R y) :
    ∀ᶠ u in 𝓝 (L.q y), accurate A L.chart.i R.chart.i u := by
  obtain ⟨z,rfl,hl,hr⟩ := Sources.common hy
  exact accurate_near A hl hr

theorem read_reverse {y : E d × E d} (hy : L.both R y) :
    ∀ᶠ u in 𝓝 (R.q y), accurate A R.chart.i L.chart.i u := by
  obtain ⟨z,rfl,hl,hr⟩ := Sources.common hy
  exact accurate_near A hr hl

def sample (L : Site c S) (a : L.W.Column) (h : ℝ) (I x : E d) :=
  columnScale d L.t h * state L.G.S L.t a.a h I x

def inserted (A : Sources C B tube) (L : Site c S) (a : L.W.Column) (h : ℝ) (I : E d) :=
  (A.src L.chart.i).insert (a.normalizedVector h I)

theorem read_inserted (i : ι) (a : L.W.Column) (h : ℝ) (I : E d) :
    ∀ᵐ u ∂(volume : Measure (E d)), (A.base i).channel (inserted A L a h I) u =
      (A.read i L.chart.i).c u * sample L a h I ((A.read i L.chart.i).f u) :=
  (A.read i L.chart.i).read _ (a.eval_ae h I)

theorem sample_active (a : L.W.Column) (h : ℝ) (I x : E d)
    (hx : sample L a h I x ≠ 0) : ∃ u ∈ tsupport a.a, u.2.1 = x := by
  by_contra hn
  have he (z : E d) : a.a (h,x,z,I) = 0 := by
    by_contra hz
    exact hn ⟨_,subset_closure hz,rfl⟩
  exact hx (by simp [sample,state,Left.wave,he])

end BerryTabor.Canonical.Transport.Rephase
