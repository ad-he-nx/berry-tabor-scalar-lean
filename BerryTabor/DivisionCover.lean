module

public import BerryTabor.DivisionCompare

@[expose] public section


/-! # Lifting angular symbols against a finite site cover -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport Transport.Rephase Angular
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {tube : Set (E d) → Set X} (A : Sources C B tube)

open Division
open RapidModes (TestCut)
namespace Orbit
variable (k : ℝ → lattice d) {x : E d}

variable {n : ℕ} {O : Set (E d)} {R : Fin n → Site c S}
    {α : Fin n → Angle d × E d → ℂ}
    {a b : ∀ i, (R i).W.Column}
    {V : Polar.Map (State d) (Lp ℂ 2 m)}

def charts (R : Fin n → Site c S) : Charts d n (Lp ℂ 2 m) where
  q i := (R i).q
  p i := (R i).p
  r i := (R i).chart.a.val
  t i := (R i).t
  G i := (R i).G
  W i := (R i).W
  insert i := (A.src (R i).chart.i).insert

def weighted (α : Angle d × E d → ℂ) (b : Polar.Factor O) (z : Angle d × E d) :=
  α z * b.f z.2 z.1

theorem weighted_profile {f : Polar.Factor O} (ha : ∀ i, (R i).Profile (a i) (α i))
    (hm : (charts A R).Match a b f) (i : Fin n) :
    (R i).Profile (b i) (weighted (α i) f) := by
  constructor
  · intro z hz
    obtain ⟨⟨y,I⟩,hy,rfl⟩ := hz
    have hh := hm i I y
    change (b i).onGraph I y = (a i).onGraph I y *
      f.f I (FourierLocal.torus ((R i).G.z (y,I)).1) at hh
    have gp := (ha i).graph _ ⟨_,hy,rfl⟩
    have hp := (R i).proj_z _ hy
    rw [hp] at gp ⊢
    rw [Window.Column.onGraph,Window.Column.onGraph,dite_eq_left hy,dite_eq_left hy,gp] at hh
    have hp' : ((R i).G.z (y,I)).2 = I := congrArg Prod.snd hp
    rw [hh,weighted,mul_assoc]
    simp only [down,hp']
  · intro z hz hn
    exact (ha i).active z hz (left_ne_zero_of_mul hn)

theorem enlarge_cover (ha : ∀ i, (R i).Profile (a i) (α i))
    (hv : (charts A R).represents a c.offset V) :
    ∃ (R' : Fin n → Site c S) (a' : ∀ i, (R' i).W.Column),
      (charts A R').Room a' ∧ (∀ i, (R' i).Profile (a' i) (α i)) ∧
        (charts A R').represents a' c.offset V := by
  choose R' a' hr he hg using fun i => (R i).enlarge_column A (a i)
  refine ⟨R',a',hr,fun i => hg i _ (ha i),?_⟩
  intro h hh z
  simp only [hv h hh z,Charts.packet]
  exact Finset.sum_congr rfl fun i _ => he i h _

theorem packet_sum (R : Fin n → Site c S) (a : ∀ i, (R i).W.Column) (h : ℝ) :
    (∑ i, packet A k (R i) (a i)) h = (charts A R).packet a h (path c k h) := by
  rw [Finset.sum_apply]
  rfl

theorem synthesized_mem {T : ℝ → Lp ℂ 2 m} (R : Fin n → Site c S)
    (b : ∀ i, (R i).W.Column)
    (he : ∀ᶠ h in 𝓝[>] 0, (charts A R).packet b h (path c k h) = T h) :
    T ∈ packets A c S k := by
  refine germs A k ((packets A c S k).sum_mem (t := Finset.univ) fun i _ => mem A k (R i) (b i)) ?_
  filter_upwards [he] with h hh
  rwa [packet_sum]

end Orbit
end BerryTabor.Canonical.Unity
