module

public import BerryTabor.DivisionSymbol
public import BerryTabor.DivisionProfileFactor
public import BerryTabor.RephasePairwise

@[expose] public section


/-! # The additive class of sampled calibrated columns -/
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

def path (c : C.Choice) (k : ℝ → lattice d) (h : ℝ) :=
  PhaseShift.point c.offset h (k h)

def packet (L : Site c S) (a : L.W.Column) : ℝ → Lp ℂ 2 m :=
  fun h => inserted A L a h (path c k h)

def packets (c : C.Choice) (S : C.Primitive) (k : ℝ → lattice d) :
    AddSubgroup (ℝ → Lp ℂ 2 m) :=
  AddSubgroup.closure {T | (T =ᶠ[𝓝[>] 0] 0) ∨ ∃ (L : Site c S) (a : L.W.Column), T = packet A k L a}

theorem mem (L : Site c S) (a : L.W.Column) : packet A k L a ∈ packets A c S k :=
  AddSubgroup.subset_closure (.inr ⟨L,a,rfl⟩)

theorem germs {T U : ℝ → Lp ℂ 2 m} (ht : T ∈ packets A c S k)
    (hu : T =ᶠ[𝓝[>] 0] U) : U ∈ packets A c S k := by
  have he : U - T =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [hu] with h hh
    simp [hh]
  have hs : U - T ∈ packets A c S k := AddSubgroup.subset_closure (.inl he)
  simpa only [sub_add_cancel] using (packets A c S k).add_mem hs ht

theorem packet_bounded (ht : Tendsto (path c k) (𝓝[>] 0) (𝓝 x))
    (L : Site c S) (a : L.W.Column) : Bounded (packet A k L a) := by
  let M := (A.src L.chart.i).insert
  have hu := Real.continuous_sqrt.continuousAt.tendsto.comp (a.limit a ht).norm
  simp only [Function.comp_def,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    Real.sqrt_sq (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at hu
  refine ⟨‖M‖ * (Real.sqrt ‖a.pairingLimit a x‖ + 1),by positivity,?_⟩
  filter_upwards [hu.eventually (gt_mem_nhds (lt_add_one _))] with h hh
  exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_of_lt hh) (norm_nonneg _))

theorem bounded (ht : Tendsto (path c k) (𝓝[>] 0) (𝓝 x)) :
    ∀ T ∈ packets A c S k, Bounded T := by
  intro T hu
  induction hu using AddSubgroup.closure_induction with
  | mem T hh =>
    rcases hh with he | ⟨L,a,rfl⟩
    · exact Bounded.zero.congr he.symm
    · exact packet_bounded A k ht L a
  | zero => exact .zero
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | neg _ _ h => exact h.neg

theorem sufficient {O : Set (E d)} {cut : TestCut O} {V : Polar.Map (State d) (Lp ℂ 2 m)}
    (hs : ∀ (L : Site c S) (a : L.W.Column), L.W.Room a →
      Leading (packets A c S k) cut c.offset V (packet A k L a)) :
    ∀ T ∈ packets A c S k, Leading (packets A c S k) cut c.offset V T := by
  intro T hu
  induction hu using AddSubgroup.closure_induction with
  | mem T hh =>
    rcases hh with he | ⟨L,a,rfl⟩
    · exact Leading.zero.congr (.of_eventuallyEq he)
    · obtain ⟨R,b,hb,he,-⟩ := L.enlarge_column A a
      exact (hs R b hb).congr (.of_eventuallyEq (.of_forall fun h => he h _))
  | zero => exact .zero
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | neg _ _ h => exact h.neg

end Orbit
end BerryTabor.Canonical.Unity
