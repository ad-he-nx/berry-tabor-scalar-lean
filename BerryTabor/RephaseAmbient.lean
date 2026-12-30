module

public import BerryTabor.RephaseRead

@[expose] public section


/-!
# Equality of the inserted ambient vectors

Test in both source charts and use the exact square channel identity.
The readings need agree only on support of the testing column in each
chart. No global injectivity of an extended coordinate map is needed.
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
    {a : L.W.Column} {b : R.W.Column}

theorem matched_inner (h : ℝ) (I : E d)
    (he : ∀ u ∈ tsupport a.a,
      (A.read L.chart.i L.chart.i).c u.2.1 * sample L a h I u.2.1 =
      (A.read L.chart.i R.chart.i).c u.2.1 *
        sample R b h I ((A.read L.chart.i R.chart.i).f u.2.1)) :
    inner ℂ (inserted A L a h I) (inserted A L a h I) =
    inner ℂ (inserted A L a h I) (inserted A R b h I) := by
  let U := (A.src L.chart.i).insert (a.normalizedVector h I)
  let V := (A.src R.chart.i).insert (b.normalizedVector h I)
  have heq (v : Lp ℂ 2 m) : inner ℂ U v =
      inner ℂ ((A.base L.chart.i).channel U) ((A.base L.chart.i).channel v) :=
    (A.channel L R).local_inner _ v
  change inner ℂ U U = inner ℂ U V
  rw [heq U,heq V,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read_inserted A L.chart.i a h I, read_inserted A L.chart.i b h I]
    with x hx hy
  change inner ℂ ((A.base L.chart.i).channel (inserted A L a h I) x)
    ((A.base L.chart.i).channel (inserted A L a h I) x) =
    inner ℂ ((A.base L.chart.i).channel (inserted A L a h I) x)
      ((A.base L.chart.i).channel (inserted A R b h I) x)
  rw [hx,hy,A.identity,id_eq]
  by_cases hn : sample L a h I x = 0
  · rw [hn,mul_zero,inner_zero_left,inner_zero_left]
  obtain ⟨u,hu,rfl⟩ := sample_active a h I x hn
  rw [he u hu]

theorem ambient_eq
    (E : Rephase.Base (A.connection L R).F (half (A.connection L R).F))
    (hl : ∀ u ∈ tsupport a.a, accurate A L.chart.i R.chart.i u.2.1 ∧ u.2.1 ∈ E.e.source)
    (hr : ∀ u ∈ tsupport b.a, accurate A R.chart.i L.chart.i u.2.1 ∧
      (A.read R.chart.i L.chart.i).f u.2.1 ∈ E.e.source)
    (he : sameColumn (A.connection L R) E b a)
    {h : ℝ} (hh : 0 < h) {I : Stationary.E d} (hi : c.sampled I h) :
    inserted A L a h I = inserted A R b h I := by
  have eq (x) (hx : x ∈ E.e.source) : sample L a h I x =
      half (A.read L.chart.i R.chart.i).f x *
        sample R b h I ((A.read L.chart.i R.chart.i).f x) := he h hh I hi x hx
  have h₁ : inner ℂ (inserted A L a h I) (inserted A L a h I) =
      inner ℂ (inserted A L a h I) (inserted A R b h I) := by
    apply matched_inner
    intro u hu
    obtain ⟨⟨hs,hc,_⟩,hx⟩ := hl u hu
    rw [hs,one_mul,hc,eq _ hx]
  have h₂ : inner ℂ (inserted A R b h I) (inserted A R b h I) =
      inner ℂ (inserted A R b h I) (inserted A L a h I) := by
    apply matched_inner
    intro u hu
    obtain ⟨⟨hs,_,hf,hw⟩,hx⟩ := hr u hu
    rw [hs,one_mul,eq _ hx,hf,← mul_assoc,hw,one_mul]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,h₁,h₂,sub_self,sub_self,sub_self]

end BerryTabor.Canonical.Transport.Rephase
