module

public import BerryTabor.DivisionOrbit

@[expose] public section


/-!
# Comparing one packet with a sum of overlapping angular pieces

Each summand is rephased separately. The final cancellation is performed
in a single receiving chart and holds on a neighborhood of the action.
-/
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

open Window.Column
variable {n : ℕ} {L : Site c S} {a b : L.W.Column}

theorem same_chart (ht : Tendsto (path c k) (𝓝[>] 0) (𝓝 x))
    (he : ∀ᶠ I in 𝓝 x, ∀ z ∈ L.chart.piece.source, z.2 = I →
      a.a (L.location z) = b.a (L.location z)) :
    Modulo (packets A c S k) (packet A k L a) (packet A k L b) := by
  have hh : ∀ᶠ I in 𝓝 x, ∀ y, a.onGraph I y = (1:ℂ) * b.onGraph I y := by
    filter_upwards [he] with I hI y
    rw [one_mul]
    by_cases hy : (y,I) ∈ L.G.D
    · have hp := L.proj_z _ hy
      have hh := hI (L.G.z (y,I)) ⟨_,hy,rfl⟩ (congrArg Prod.snd hp)
      change a.a (0,L.q _,L.proj _) = b.a (0,L.q _,L.proj _) at hh
      rw [hp] at hh
      simpa only [onGraph,dite_eq_left hy] using hh
    · simp [onGraph,hy]
  obtain ⟨r,hr⟩ := subtract_divide_at (C := a) (D := b)
    (f := fun _ => 1) contDiff_const hh
  refine ⟨packet A k L r,mem A k L r,?_⟩
  filter_upwards [ht.eventually hr,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  have he := hh h hp
  rw [one_smul] at he
  simp only [packet,inserted,← map_sub,he]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,← RCLike.real_smul_eq_coe_smul]
  rfl

theorem compare (ht : Tendsto (path c k) (𝓝[>] 0) (𝓝 x))
    {R : Fin n → Site c S} {u : ∀ i, (R i).W.Column}
    {g : Angle d × E d → ℂ} {f : Fin n → Angle d × E d → ℂ}
    (ha : L.W.Room a) (hu : ∀ i, (R i).W.Room (u i))
    (ga : L.Profile a g) (gu : ∀ i, (R i).Profile (u i) (f i))
    (nz : ∀ i t, f i t ≠ 0 → g t ≠ 0)
    (he : ∀ᶠ I in 𝓝 x, ∀ t, g (t,I) = ∑ i, f i (t,I)) :
    Modulo (packets A c S k) (packet A k L a) (∑ i, packet A k (R i) (u i)) := by
  choose v r _ _ gv hv using fun i => pairwise A ha (hu i) ga (gu i) (nz i)
  have hsum : Modulo (packets A c S k) (packet A k L a) (packet A k L (total v)) := by
    apply same_chart A k ht
    filter_upwards [he] with I hI z hz heq
    change a.a (0,L.q z,L.proj z) = _
    rw [ga.graph _ hz,total_apply,show g (down z) = ∑ i, f i (down z) from
      by change g (_,z.2) = ∑ i, f i (_,z.2); rw [heq,hI],Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ((gv i).graph z hz).symm
  have htotal : packet A k L (total v) = ∑ i, packet A k L (v i) := by
    funext h
    rw [Finset.sum_apply]
    exact total_inserted A v h _
  rw [htotal] at hsum
  refine hsum.trans (.symm (.sum fun i => ?_))
  refine ⟨packet A k (R i) (r i),mem A k _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
  simp only [packet,path,hv i h hp _ (sampled_point c h (k h)),add_sub_cancel_left]
  rfl

end Orbit
end BerryTabor.Canonical.Unity
