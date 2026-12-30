module

public import BerryTabor.DivisionCover

@[expose] public section


/-! # Exact principal spanning from the angular partition of unity -/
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
    {a : ∀ i, (R i).W.Column}
    {V W : Polar.Map (State d) (Lp ℂ 2 m)}

theorem leading (ht : Tendsto (path c k) (𝓝[>] 0) (𝓝 x))
    (ho : IsOpen O) (hx : x ∈ O) (ha : ∀ i, (R i).Profile (a i) (α i))
    (hone : ∀ y ∈ O, ∀ t, (∑ i, α i (t,y)) = 1)
    (hv : (charts A R).represents a c.offset V) :
    ∃ B : TestCut O, ∀ T ∈ packets A c S k, Leading (packets A c S k) B c.offset V T := by
  obtain ⟨R,a,hr,hg,hv⟩ := enlarge_cover A ha hv
  obtain ⟨B,hB⟩ := Charts.lift_probe hr hv ho hx ht
  refine ⟨B.cut,sufficient A k ?_⟩
  intro L u hu
  obtain ⟨b,hb,he⟩ := L.profile_factor u ho hx
  obtain ⟨w,v,M,hw,hm,hM,hv⟩ := hB b
  have hc : Modulo (packets A c S k) (packet A k L u) (∑ i, packet A k (R i) (w i)) := by
    refine compare A k ht hu hw (L.has_profile u) (weighted_profile A hg hm) ?_ ?_
    · intro i z hn
      exact hb _ _ (right_ne_zero_of_mul hn)
    · filter_upwards [he,ho.mem_nhds hx] with y hy hyo t
      simp only [weighted,← Finset.sum_mul,hone y hyo t,one_mul,hy]
  have hs : ∀ᶠ h in 𝓝[>] 0, (charts A R).packet w h (path c k h) = realize V v h :=
    hv.mono fun _ h => h.2.2
  refine ⟨v,⟨M,hM,hv.mono fun _ h => h.1⟩,hv.mono (fun _ h => h.2.1),
    synthesized_mem A k R w hs,hc.trans (.of_eventuallyEq ?_)⟩
  filter_upwards [hs] with h hh
  exact (packet_sum A k R w h).trans hh

theorem span (ho : IsOpen O) (ha : ∀ i, (R i).Profile (a i) (α i))
    (hone : ∀ y ∈ O, ∀ t, (∑ i, α i (t,y)) = 1)
    (hv : (charts A R).represents a c.offset V)
    {s : ℕ} {R' : Fin s → Site c S} {b : ∀ i, (R' i).W.Column}
    (hw : (charts A R').represents b c.offset W) :
    Polar.PrincipalSpan O c.offset V W := by
  intro x hx
  obtain ⟨k,hk⟩ := mid_tendsto c.offset (0 : lattice d) () x
  have ht : Tendsto (path c k) (𝓝[>] 0) (𝓝 x) := by
    change Tendsto (fun h => h • ((k h : E d) + c.offset h ())) _ _
    simpa [mid] using hk
  obtain ⟨B,hB⟩ := leading A k ht ho hx ha hone hv
  refine ⟨k,hk,Division.principal ?_ (bounded A k ht) hB⟩
  apply synthesized_mem A k R' b
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (hw h hh (k h)).symm

end Orbit
end BerryTabor.Canonical.Unity
