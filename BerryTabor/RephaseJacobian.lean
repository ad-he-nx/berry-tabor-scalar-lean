module

public import BerryTabor.RephaseColumns

@[expose] public section


/-! # Half-density charts are available at every regular transition -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {F : E d → E d} {x : E d}

def half (F : E d → E d) (x : E d) : ℂ :=
  Real.sqrt |(fderiv ℝ F x).det|

theorem half_smooth (hf : ContDiff ℝ ∞ F) (hn : (fderiv ℝ F x).det ≠ 0) :
    ContDiffAt ℝ ∞ (half F) x := by
  have hc := (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (((Morse.det_smooth.contDiffAt.comp x hc).abs hn).sqrt (abs_ne_zero.mpr hn))

theorem half_ne (hn : (fderiv ℝ F x).det ≠ 0) : half F x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hn)).ne'

theorem density_chart (hf : ContDiff ℝ ∞ F) (hi : Function.Injective (fderiv ℝ F x))
    {U : Set (E d)} (hu : U ∈ 𝓝 x) :
    ∃ B : Base F (half F), x ∈ B.e.source ∧ B.e.source ⊆ U ∧ (B.e : E d → E d) = F := by
  let L := (fderiv ℝ F x).toLinearMap
  have hb : Function.Bijective L := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let T := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
  obtain ⟨e,he,hx,hs⟩ := near_equiv (f := F) (x₀ := x) (T := T)
    (.of_forall fun _ => hf.contDiffAt) ((hf.differentiable (by simp)) x).hasFDerivAt
  have hd : ContinuousAt (fun y => (fderiv ℝ F y).det) x :=
    (Morse.det_smooth.continuous.comp (hf.fderiv_right (m:=∞) (by simp)).continuous).continuousAt
  let D := {y | y ∈ U ∧ (fderiv ℝ F y).det ≠ 0 ∧ ContDiffAt ℝ ∞ e.symm (F y)}
  have hm : D ∈ 𝓝 x :=
    inter_mem hu ((hd.eventually_ne (invertible_det hi)).and (hf.continuous.continuousAt.eventually hs))
  let r := e.restr D
  have hin : r.source ⊆ D :=
    (show r.source ⊆ interior D by rw [OpenPartialHomeomorph.restr_source]; exact inter_subset_right).trans
      interior_subset
  have hr : x ∈ r.source := by
    rw [OpenPartialHomeomorph.restr_source]
    exact ⟨hx,mem_interior_iff_mem_nhds.mpr hm⟩
  have hh : (r : E d → E d) = F := he
  have hback : ∀ y ∈ r.target, ContDiffAt ℝ ∞ r.symm y := by
    intro y hy
    have hc := (hin (r.map_target hy)).2.2
    rw [← hh,r.right_inv hy] at hc
    exact hc
  exact ⟨⟨r,fun z _ => congrFun hh z,hback,fun _ hz => half_smooth hf (hin hz).2.1,
      fun _ hz => half_ne (hin hz).2.1⟩,hr,fun _ hz => (hin hz).1,hh⟩

end BerryTabor.Canonical.Transport.Rephase
