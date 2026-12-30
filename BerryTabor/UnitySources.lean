module

public import BerryTabor.UnitySum

@[expose] public section


/-!
# Configuration chart data before choosing any phase or amplitude

Each source has a measuring channel equal to one on the support of
its cutoff. The transition into that channel records the coordinate
and half-density changes. All conditions concern the configuration
charts or the action-angle parametrization of physical covectors.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
open MeasureTheory UnitAddTorus Angular
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U V : Source m d X}
variable {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {tube : Set (E d) → Set X}
    {H : X → ℝ} {K O : Set (E d)}

structure Sources (C : Configurations D ι) (B : Cross.Partition m J d X)
    (tube : Set (E d) → Set X) where
  phaseSpace : Base D → X
  injective : Function.Injective phaseSpace
  tubes : ∀ x : Cover D, ∀ L ⊆ D, IsCompact L → x.val.2 ∈ L → phaseSpace (projectBase x) ∈ tube L
  src : ι → Source m d X
  represents : ∀ i (x : Cover D), projectBase x ∈ C.U i →
    (src i).physical (C.q i x.val,C.p i x.val) = phaseSpace (projectBase x)
  fiber : ∀ i (x : Cover D), projectBase x ∈ C.U i →
    Function.Injective (fun ξ => (src i).physical (C.q i x.val,ξ))
  base : ι → BaseChannel m (volume : Measure (E d))
  covers : ∀ i u, (src i).cut.val u ≠ 0 → (base i).χ.val u = 1
  read : ∀ i j, (src j).Transition (base i) (src i).physical
  identity : ∀ i, (read i i).f = id
  agrees : ∀ i j (x : Cover D), projectBase x ∈ C.U i → projectBase x ∈ C.U j →
    (read i j).f (C.q i x.val) = C.q j x.val
  nonzero : ∀ i j (x y : Cover D), projectBase x ∈ C.U i → projectBase y ∈ C.U j →
    (read i j).f (C.q i x.val) = C.q j y.val → (read i j).c (C.q i x.val) ≠ 0
  half : ∀ i j (x : Cover D), projectBase x ∈ C.U i → projectBase x ∈ C.U j →
    (read i j).c (C.q i x.val) = (Real.sqrt |(fderiv ℝ (read i j).f (C.q i x.val)).det| : ℂ)
  move : ∀ i j, (src i).Transition (B.chart j) (B.physical j)
  cocycle : ∀ i j k, ∀ x ∈ tsupport (move i k).c ∩ tsupport (move j k).c,
    (move j k).f x = (read i j).f ((move i k).f x)
  inverse : ∀ i k, ∃ e : OpenPartialHomeomorph (E d) (E d),
    (e : E d → E d) = (move i k).f ∧
    (∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y) ∧ tsupport (move i k).c ⊆ e.source

namespace Sources
variable (A : Sources C B tube) {i j : ι} {x y : Cover D}

theorem left_unit (hi : projectBase x ∈ C.U i) :
    (A.read i i).c (C.q i x.val) = 1 := by
  rw [A.half i i x hi hi,A.identity i,fderiv_id]
  simp
  change |LinearMap.det (LinearMap.id : E d →ₗ[ℝ] E d)| = 1
  simp

theorem regular (hi : projectBase x ∈ C.U i) (hj : projectBase x ∈ C.U j) :
    Function.Injective (fderiv ℝ (A.read i j).f (C.q i x.val)) := by
  have hn := A.nonzero i j x x hi hj (A.agrees i j x hi hj)
  rw [A.half i j x hi hj] at hn
  have he : (fderiv ℝ (A.read i j).f (C.q i x.val)).det ≠ 0 := by
    intro he
    exact hn (by simp [he])
  let f := fderiv ℝ (A.read i j).f (C.q i x.val)
  exact ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det f.toLinearMap).mpr (isUnit_iff_ne_zero.mpr he))).1

theorem related (hi : projectBase x ∈ C.U i) (hj : projectBase x ∈ C.U j) :
    Related (C.q i) (C.p i) (C.q j) (C.p j) (A.read i j).f x.val := by
  have hf := A.agrees i j x hi hj
  have hn := A.nonzero i j x x hi hj hf
  have he := (A.read i j).compatible _ (subset_closure hn) (C.p j x.val)
  rw [hf,A.represents j x hj,← A.represents i x hi] at he
  have hp := A.fiber i x hi he
  refine ⟨hf,fun v => ?_⟩
  rw [← covector_apply,hp]

theorem change (hi : projectBase x ∈ C.U i) (hj : projectBase x ∈ C.U j) :
    Change (C.q i) (C.p i) (C.q j) (C.p j) x.val (A.read i j).f := by
  refine ⟨(A.read i j).smooth,?_,?_⟩
  · filter_upwards [C.domain_near hi,C.domain_near hj] with y hy hy'
    obtain ⟨hm,h₁⟩ := hy
    obtain ⟨_,h₂⟩ := hy'
    exact A.regular (x := ⟨y,hm⟩) h₁ h₂
  · filter_upwards [C.domain_near hi,C.domain_near hj] with y hy hy'
    obtain ⟨hm,h₁⟩ := hy
    obtain ⟨_,h₂⟩ := hy'
    exact A.related (x := ⟨y,hm⟩) h₁ h₂

theorem identifies (hi : projectBase x ∈ C.U i) (hj : projectBase y ∈ C.U j)
    (hq : (A.read i j).f (C.q i x.val) = C.q j y.val)
    (hp : covector (A.read i j).f (C.q i x.val) (C.p j y.val) = C.p i x.val) :
    (A.src j).physical (C.q j y.val,C.p j y.val) =
      (A.src i).physical (C.q i x.val,C.p i x.val) := by
  have h := (A.read i j).compatible _ (subset_closure (A.nonzero i j x y hi hj hq)) (C.p j y.val)
  rw [hq,hp] at h
  exact h.symm

end Sources
end BerryTabor.Canonical.Unity
