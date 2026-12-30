module

public import BerryTabor.CanonicalFrame
public import BerryTabor.CanonicalInverse

@[expose] public section


/-! # Inverting the sheared projection of a local canonical map -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


def CanonicalAt (q p : V × V → V) (x : V × V) :=
  ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ p x ∧ Symplectic (fderiv ℝ q x) (fderiv ℝ p x)

variable {q p : V × V → V} {x : V × V}

def project (q p : V × V → V) (t : ℝ) (x : V × V) := (q x + t • p x,x.2)

theorem CanonicalAt.derivative (h : CanonicalAt q p x) (t : ℝ) :
    HasFDerivAt (project q p t) (mixed (fderiv ℝ q x) (fderiv ℝ p x) t) x :=
  ((h.1.differentiableAt (by simp)).hasFDerivAt.add
    ((h.2.1.differentiableAt (by simp)).hasFDerivAt.const_smul t)).prodMk
      (hasFDerivAt_snd)

def InverseAt (q p : V × V → V) (t : ℝ) (z : V × V → V × V) (y : V × V) :=
  ContDiffAt ℝ ∞ z y ∧ CanonicalAt q p (z y) ∧ project q p t (z y) = y ∧
  ∀ v, mixed (fderiv ℝ q (z y)) (fderiv ℝ p (z y)) t (fderiv ℝ z y v) = v


theorem projection [FiniteDimensional ℝ V]
    (h : ∀ᶠ u in 𝓝 x, CanonicalAt q p u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ z : V × V → V × V,
      (∀ᶠ u in 𝓝 x, z (project q p t u) = u) ∧
      ∀ᶠ y in 𝓝 (project q p t x), InverseAt q p t z y := by
  have hc := h.self_of_nhds
  filter_upwards [hc.2.2.regular] with t ht
  obtain ⟨T,hT⟩ := ht
  have hs : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ (project q p t) u := by
    filter_upwards [h] with u hu
    exact (hu.1.add (hu.2.1.const_smul t)).prodMk contDiffAt_snd
  obtain ⟨e,he,hx,hi⟩ := near_equiv hs (T := T) (by rw [hT]; exact hc.derivative t)
  have hy : project q p t x ∈ e.target := by rw [← he]; exact e.map_source hx
  have ht := (e.continuousAt_symm hy).tendsto
  rw [show e.symm (project q p t x) = x by rw [← he,e.left_inv hx]] at ht
  refine ⟨e.symm, by rw [← he]; exact Eventually.mono (e.open_source.mem_nhds hx) fun _ hu => e.left_inv hu,?_⟩
  filter_upwards [hi,ht.eventually h,e.open_target.mem_nhds hy] with y hi hc hy
  have heq : project q p t ∘ e.symm =ᶠ[𝓝 y] id := by
    rw [← he]
    exact Eventually.mono (e.open_target.mem_nhds hy) fun _ hu => e.right_inv hu
  refine ⟨hi,hc,heq.eq_of_nhds,fun v => ?_⟩
  have hd := ((hc.derivative t).comp y (hi.differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id y)) v

end BerryTabor.Canonical

