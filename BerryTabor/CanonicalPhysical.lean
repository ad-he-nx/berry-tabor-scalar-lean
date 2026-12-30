module

public import BerryTabor.CanonicalTubes
public import BerryTabor.MatchingLocalFourierChannel
public import BerryTabor.MatrixGluing

@[expose] public section


/-! # From local half-density columns to the global overlap test

A square partition localizes both physical columns to the same Euclidean
coordinates. The finite expansion within each such coordinate chart can
use unrelated shears, phases and action labels. No estimate of the scalar
products is assumed.
-/
noncomputable section
namespace BerryTabor.Canonical.Cross
open MeasureTheory Set Stationary Topology Filter Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {L R : Set (E d)} {X : Type} {S T : Set X}
    {M J : Type} [MeasurableSpace M] {m : Measure M} [Fintype J]
    {θ η : Offset d} {A B : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}

structure Partition (m : Measure M) (J : Type) [Fintype J] (d : ℕ) (X : Type) where
  chart : J → BaseChannel m (volume : Measure (E d))
  square : ∀ x, ∑ j, (chart j).χ.val x ^ 2 = 1
  physical : J → E d × E d → X

theorem Partition.inner_sum (P : Partition m J d X) (u v : Lp ℂ 2 m) :
    ∑ j, inner ℂ ((P.chart j).channel u) ((P.chart j).channel v) = inner ℂ u v := by
  simp_rw [BaseChannel.inner_channel]
  rw [← integral_finsetSum _ (fun j _ => (P.chart j).integrable_inner u v),L2.inner_def]
  simp only [← Finset.sum_smul,P.square,one_smul]

structure LocalColumn (physical : E d × E d → X) (L : Set (E d)) (S : Set X) where
  q : E d × E d → E d
  p : E d × E d → E d
  r : E d × E d
  t : ℝ
  G : Patch q p r t
  W : Window G
  C : W.Column
  tube : InTube physical G L S

/-- Only active Fourier modes need to agree with the local formulas. -/
def Localized (P : Partition m J d X) (θ : Offset d)
    (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)) (L : Set (E d)) (S : Set X) : Prop :=
  ∀ j, ∃ (n : ℕ) (C : Fin n → LocalColumn (P.physical j) L S),
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d, Polar.actionPoint θ h z ∈ L →
      (P.chart j).channel (A h (mFourierLp 2 z)) =
        (∑ i, (C i).C.A θ) h (mFourierLp 2 z)

theorem Localized.overlap {P : Partition m J d X}
    (ha : Localized P θ A L S) (hb : Localized P η B R T)
    (hL : IsCompact L) (hR : IsCompact R) :
    Nonstationary.Overlap θ η A B L R S T := by
  classical
  choose n C hc using ha
  choose l D hd using hb
  have ho (j : J) : Nonstationary.Overlap θ η (∑ i, (C j i).C.A θ)
      (∑ k, (D j k).C.A η) L R S T :=
    Nonstationary.Overlap.sum fun i k =>
      Cross.overlap (C j i).C (D j k).C θ η hL hR (C j i).tube (D j k).tube
  choose b p hp using fun j => ho j
  let I := Σ j : J, Fin (b j)
  let e := Fintype.equivFin I
  let term (i : I) := p i.1 i.2
  refine ⟨Fintype.card I,fun k => term (e.symm k),?_⟩
  filter_upwards [eventually_all.mpr hc,eventually_all.mpr hd,eventually_all.mpr hp]
    with h ha hb hv
  intro z w hz hw
  rw [← P.inner_sum,← Equiv.sum_comp e (fun k => (term (e.symm k)).value h z w)]
  simp only [Equiv.symm_apply_apply]
  unfold I at *
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [ha j z hz,hb j w hw]
  exact hv j z w hz hw

end BerryTabor.Canonical.Cross

namespace BerryTabor.Foliation
open MeasureTheory IntegralActions Toroidal Canonical.Cross
open RapidModes (Patch)

variable {b n : ℕ} {ι : Type*} [Nonempty ι] {X M J : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [MeasurableSpace M] {m : Measure M} [Fintype J]
    (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

/-- The remaining chart hypotheses are individual ones. Exact finite local
column formulas in the shared half-density partition suffice for every
interaction field of the conditional global theorem. -/
def physicalKernels {u : A.atlas.fixed} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {a c : ℝ}
    (base : Canonical.Cross.Partition m J (n+2) X)
    (F : ∀ e : Patch (A.chartDomain u a c), Polar.MatrixChart P e.K
      (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart))
    (h : ∀ e : Patch (A.chartDomain u a c), ∀ S ⊆ (F e).D, IsCompact S →
      Localized base (F e).θ (F e).A S (A.fullTube e.chart S)) :
    A.MatrixKernels g p u P a c where
  chart := F
  interaction e f _ S hS hs R hR hr _ := (h e S hS hs).overlap (h f R hR hr) hs hr

end BerryTabor.Foliation
