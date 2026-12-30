module

public import BerryTabor.CubeLocal

@[expose] public section


/-!
# Calculus of parametrized smooth functions

The parameter need not belong to a vector space. A family is smooth
in its spatial variables, and every spatial derivative is jointly
continuous. The higher chain rule thus gives closure under composition.
-/

noncomputable section

namespace BerryTabor.Cube

open Filter MeasureTheory Set Topology
open scoped ContDiff

variable {E F G Z Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace Z] [TopologicalSpace Y]

structure Family (f : Z → E → F) : Prop where
  smooth : ∀ z, ContDiff ℝ ∞ (f z)
  joint : Joint f

namespace Family

variable {f : Z → E → F} {g : Z → F → G}

theorem continuous (hf : Family f) : Continuous (Function.uncurry f) :=
  hf.joint.continuous

theorem constant {u : E → F} (h : ContDiff ℝ ∞ u) : Family (fun _ : Z => u) :=
  ⟨fun _ => h,fun _ => (h.continuous_iteratedFDeriv (by simp)).comp continuous_snd⟩

theorem reparam (hf : Family f) {p : Y → Z} (hp : Continuous p) :
    Family (fun y => f (p y)) :=
  ⟨fun y => hf.smooth (p y), fun i =>
    (hf.joint i).comp ((hp.comp continuous_fst).prodMk continuous_snd)⟩

theorem derivative (hf : Family f) : Family (fun z => fderiv ℝ (f z)) :=
  ⟨fun z => (hf.smooth z).fderiv_right (by simp),hf.joint.derivative⟩

theorem prodMk {u : Z → E → G} (hf : Family f) (hu : Family u) :
    Family (fun z x => (f z x,u z x)) := by
  refine ⟨fun z => (hf.smooth z).prodMk (hu.smooth z),fun k => ?_⟩
  have he (z : Z) (x : E) :
      iteratedFDeriv ℝ k (fun y => (f z y,u z y)) x =
        (iteratedFDeriv ℝ k (f z) x).prod (iteratedFDeriv ℝ k (u z) x) :=
    iteratedFDeriv_prodMk (hf.smooth z).contDiffAt (hu.smooth z).contDiffAt (by simp)
  simp_rw [he]
  exact (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G).continuous.comp
    ((hf.joint k).prodMk (hu.joint k))

theorem comp (hg : Family g) (hf : Family f) : Family (fun z => g z ∘ f z) := by
  refine ⟨fun z => (hg.smooth z).comp (hf.smooth z),fun k => ?_⟩
  have he (z : Z) (x : E) :
      iteratedFDeriv ℝ k (g z ∘ f z) x =
        (ftaylorSeries ℝ (g z) (f z x)).taylorComp (ftaylorSeries ℝ (f z) x) k :=
    iteratedFDeriv_comp (hg.smooth z).contDiffAt (hf.smooth z).contDiffAt (by simp)
  simp_rw [he]
  apply continuous_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have hb := continuousOn_univ.mp B.analyticOnNhd_uncurry_of_multilinear.continuousOn
  have hc := (hg.joint c.length).comp (continuous_fst.prodMk hf.continuous)
  exact hb.comp (hc.prodMk (continuous_pi fun i => hf.joint (c.partSize i)))

theorem jet (hf : Family f) (k : ℕ) :
    Family (fun z => iteratedFDeriv ℝ k (f z)) := by
  induction k with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (constant (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff).comp hf
  | succ k ih =>
    rw [show (fun z => iteratedFDeriv ℝ (k+1) (f z)) = (fun z =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm ∘
        fderiv ℝ (iteratedFDeriv ℝ k (f z))) from rfl]
    exact (constant (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k+1) => E) F).symm.contDiff).comp ih.derivative

theorem add {u : Z → E → F} (hf : Family f) (hu : Family u) :
    Family (fun z x => f z x + u z x) :=
  (constant (u := fun y : F × F => y.1 + y.2)
    (contDiff_fst.add contDiff_snd)).comp (hf.prodMk hu)

theorem sub {u : Z → E → F} (hf : Family f) (hu : Family u) :
    Family (fun z x => f z x - u z x) :=
  (constant (u := fun y : F × F => y.1 - y.2)
    (contDiff_fst.sub contDiff_snd)).comp (hf.prodMk hu)

theorem param {u : Z → F} (hu : Continuous u) :
    Family (fun z (_ : E) => u z) := by
  refine ⟨fun _ => contDiff_const,fun k => ?_⟩
  cases k with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp
      (hu.comp continuous_fst)
  | succ k =>
    simp only [iteratedFDeriv_succ_const,Pi.zero_apply]
    exact continuous_const

theorem clm_apply {u : Z → E → F →L[ℝ] G} (hu : Family u) (hf : Family f) :
    Family (fun z x => u z x (f z x)) :=
  (constant (u := fun y : (F →L[ℝ] G) × F => y.1 y.2)
    (contDiff_fst.clm_apply contDiff_snd)).comp (hu.prodMk hf)

theorem smul {u : Z → E → ℝ} (hu : Family u) (hf : Family f) :
    Family (fun z x => u z x • f z x) :=
  (constant (u := fun y : ℝ × F => y.1 • y.2)
    (contDiff_fst.smul contDiff_snd)).comp (hu.prodMk hf)

theorem mul {u v : Z → E → ℝ} (hu : Family u) (hv : Family v) :
    Family (fun z x => u z x * v z x) :=
  hu.smul hv

theorem pi {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]
    {u : Z → E → ∀ i, M i} (hu : ∀ i, Family (fun z x => u z x i)) : Family u := by
  have hs : ∀ z, ContDiff ℝ ∞ (u z) :=
    fun z => contDiff_pi.mpr fun i => (hu i).smooth z
  refine ⟨hs, fun k => ?_⟩
  let L := ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin k => E) (E' := M)
  have he (z : Z) (x : E) :
      iteratedFDeriv ℝ k (u z) x =
      L (fun i => iteratedFDeriv ℝ k (fun y => u z y i) x) := by
    ext v i
    let p : (∀ i, M i) →L[ℝ] M i := ContinuousLinearMap.proj i
    have hh := p.iteratedFDeriv_comp_left ((hs z).contDiffAt (x := x)) (i := k) (by simp)
    exact (congrArg (fun A : E [×k]→L[ℝ] M i => A v) hh).symm
  simp_rw [he]
  exact L.continuous.comp (continuous_pi fun i => (hu i).joint k)

theorem sum {ι : Type*} (s : Finset ι) {u : ι → Z → E → F}
    (hu : ∀ i ∈ s, Family (u i)) : Family (fun z x => ∑ i ∈ s, u i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

end Family
end BerryTabor.Cube

