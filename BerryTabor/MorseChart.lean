module

public import BerryTabor.MorseDiagonal

@[expose] public section


/-! # Signed normal coordinates on open sets -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {f : E m → ℝ}

structure Chart (f : E m → ℝ) where
  q : Fin m → ℝ
  signs : ∀ i, q i = -1 ∨ q i = 1
  e : OpenPartialHomeomorph (E m) (E m)
  D : Set (E m)
  opened : IsOpen D
  center : 0 ∈ D
  source : D ⊆ e.source
  origin : e 0 = 0
  smooth : ∀ x ∈ D, ContDiffAt ℝ ∞ e x
  inverse : ∀ x ∈ D, ContDiffAt ℝ ∞ e.symm (e x)
  exact_form : ∀ x ∈ D, f (e x) = f 0 + form q x

theorem chart_exists (hf : ContDiff ℝ ∞ f) (hc : fderiv ℝ f 0 = 0)
    (H : Hess (E m)) (hh : H.toContinuousLinearMap = (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) 0) :
    Nonempty (Chart f) := by
  have hs : ∀ x y, H x y = H y x := by
    intro x y
    have he := (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) x y
    change H.toContinuousLinearMap x y = H.toContinuousLinearMap y x
    simp only [hh,smul_apply,he]
  obtain ⟨L,q,hq,hL⟩ := diagonal_aux H hs m (by simp [E])
  obtain ⟨g,hg,hz,_,hi,he⟩ := normal_form hf hc H hh
  let e := L.symm.toHomeomorph.toOpenPartialHomeomorph.trans g.symm
  have h0 : (0 : E m) ∈ g.target := hz ▸ g.map_source hg

  have h0' : (0 : E m) ∈ e.source :=
    ⟨mem_univ _,show L.symm 0 ∈ g.target by rwa [map_zero]⟩
  have he0 : e 0 = 0 := by
    change g.symm (L.symm 0) = _
    rw [map_zero]
    simpa only [hz] using g.left_inv hg
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [he0] using (e.continuousAt h0').tendsto
  have hl : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (L.symm.continuous.continuousAt (x := 0)).tendsto
  obtain ⟨D,hd,ho,hD⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds h0') (inter_mem (hl.eventually hi) (ht.eventually he)))
  refine ⟨⟨q,hq,e,D,ho,hD,fun x hx => (hd hx).1,he0,?_,?_,?_⟩⟩
  · intro x hx
    have hu : ContDiffAt ℝ ∞ g.symm (L.symm x) := (hd hx).2.1
    exact hu.comp x L.symm.contDiff.contDiffAt
  · intro x hx
    exact L.contDiff.contDiffAt.comp (e x) (hd hx).2.2.1
  · intro x hx
    rw [(hd hx).2.2.2,hL]
    exact congrArg (fun z => f 0 + form q z) (e.left_inv (hd hx).1)

end BerryTabor.Morse
