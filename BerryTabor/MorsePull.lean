module

public import BerryTabor.MorseUniformChart
public import BerryTabor.MorseAmplitude
public import BerryTabor.StationaryFamilyTopology

@[expose] public section


/-! # The transverse volume factor and smooth family of pulled-back amplitudes -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

namespace Joint
variable (c : Joint f) {a : P × E m → ℂ}

def core := c.D ∩ Prod.fst ⁻¹' c.base

theorem core_open : IsOpen c.core := c.opened.inter (c.base_open.preimage continuous_fst)

def domain := c.e.symm '' c.core

theorem domain_open : IsOpen c.domain :=
  c.e.symm.isOpen_image_of_subset_source c.core_open (inter_subset_left.trans c.target)

theorem zero_mem : (0 : P × E m) ∈ c.domain := by
  refine ⟨0,⟨c.center,c.base_zero⟩,?_⟩
  have he : c.e 0 = 0 := c.origin 0
  simpa only [he] using c.e.left_inv (show (0:P × E m) ∈ c.e.source from c.zero_source 0 c.center)

theorem subset_source : c.domain ⊆ c.e.source :=
  image_subset_iff.mpr fun _ hy => c.e.map_target (c.target hy.1)

theorem slice_support (hs : tsupport a ⊆ c.domain) {p : P} (hp : p ∈ c.base) :
    tsupport (slice a p) ⊆ (c.chart hp).domain := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hs (support_slice p hx)
  have he' : c.e (p,x) = y := by rw [← he,c.e.right_inv (c.target hy.1)]
  have he1 : y.1 = p := by rw [← he',c.first]
  refine ⟨y.2,?_,?_⟩
  · change (p,y.2) ∈ c.D
    rw [← he1,Prod.mk.eta]
    exact hy.1
  · change (c.e.symm (p,y.2)).2 = x
    rw [← he1,Prod.mk.eta,he]

def transverse (y : P × E m) : E m →L[ℝ] E m :=
  ((ContinuousLinearMap.snd ℝ P (E m)).comp (fderiv ℝ c.e.symm y)).comp
    (ContinuousLinearMap.inr ℝ P (E m))

theorem transverse_eq {p : P} (hp : p ∈ c.base) {x : E m} (hx : (p,x) ∈ c.D) :
    c.transverse (p,x) = fderiv ℝ (c.chart hp).e x := by
  have he : HasFDerivAt (fun z : E m => (p,z)) (ContinuousLinearMap.inr ℝ P (E m)) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hc := ((c.inverse (p,x) hx).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ P (E m)) (c.e.symm (p,x)) :=
    hasFDerivAt_snd
  exact ((hu.comp (p,x) hc).comp x he).fderiv.symm

end Joint
end BerryTabor.Morse
