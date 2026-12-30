module

public import BerryTabor.DivisionLinear

@[expose] public section


/-! # Exact first-order cancellation on an open action collar -/
noncomputable section
namespace BerryTabor.Canonical.Window.Column
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff

variable {d : ℕ} {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}
    {C D : W.Column} {U : Set (Input d)} {f : E d → ℂ}
    {x : E d}

theorem times_support (C : W.Column) (f : E d → ℂ) :
    tsupport (fun u : Input d => f u.2.2.2 * C.a u) ⊆ tsupport C.a :=
  closure_minimal (fun _ hu => subset_closure (right_ne_zero_of_mul hu)) (isClosed_tsupport _)

def times (C : W.Column) (hf : ContDiff ℝ ∞ f) : W.Column where
  a u := f u.2.2.2 * C.a u
  smooth := (hf.comp (by fun_prop : ContDiff ℝ ∞ (fun u : Input d => u.2.2.2))).mul C.smooth
  compact := C.compact.of_isClosed_subset (isClosed_tsupport _) (times_support C f)
  inside := (times_support C f).trans C.inside

theorem times_graph (C : W.Column) (hf : ContDiff ℝ ∞ f) (J y : E d) :
    (C.times hf).onGraph J y = f J * C.onGraph J y := by
  by_cases hy : (y,J) ∈ G.D <;> simp [onGraph,times,hy]

theorem times_vector (C : W.Column) (hf : ContDiff ℝ ∞ f) (h : ℝ) (J : E d) :
    (C.times hf).normalizedVector h J = f J • C.normalizedVector h J := by
  have he (x : E d) : state G.S t (C.times hf).a h J x =
      f J * state G.S t C.a h J x := by
    rw [state,state,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp [Left.wave,times,mul_assoc]
  apply Lp.ext
  filter_upwards [(C.times hf).eval_ae h J,C.eval_ae h J,Lp.coeFn_smul (f J) (C.normalizedVector h J)]
    with x heq hc hv
  rw [heq,hv,Pi.smul_apply,hc,smul_eq_mul,he,mul_left_comm]

theorem divide_at_within
    (hz : ∀ᶠ I in 𝓝 x, ∀ y, C.onGraph I y = 0)
    (hu : ∀ u ∈ tsupport C.a, U ∈ 𝓝 u) :
    ∃ B : W.Column, tsupport B.a ⊆ U ∧
      (∀ u ∈ tsupport B.a, ∃ v, (u.1,v,u.2.2) ∈ tsupport C.a) ∧
      ∀ᶠ J in 𝓝 x, ∀ h : ℝ, 0 < h → C.normalizedVector h J = h • B.normalizedVector h J := by
  obtain ⟨χ,hχ,_,hs,h₁⟩ := Critical.smooth_mask (isCompact_singleton (x := x))
    (U := {I | ∀ y, C.onGraph I y = 0}) (by intro y hy; rw [mem_singleton_iff.mp hy]; exact hz)
  let f := fun I => (χ I : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hχ
  have hz' (I y) : (C.times hf).onGraph I y = 0 := by
    rw [times_graph]
    by_cases h : I ∈ tsupport χ
    · rw [hs h y,mul_zero]
    simp [f,image_eq_zero_of_notMem_tsupport h]
  obtain ⟨B,hB,hk,he⟩ := divide_within hz' (fun u h => hu u (times_support C f h))
  refine ⟨B,hB,fun u h => ?_,?_⟩
  · obtain ⟨v,hv⟩ := hk u h
    exact ⟨v,times_support C f hv⟩
  filter_upwards [h₁ x (mem_singleton x)] with J hJ h hh
  have he' := he h hh J
  rw [times_vector,show f J = 1 from by simp [f,show χ J = 1 from hJ],one_smul] at he'
  exact he'

theorem divide_at (hz : ∀ᶠ I in 𝓝 x, ∀ y, C.onGraph I y = 0) :
    ∃ B : W.Column, ∀ᶠ J in 𝓝 x, ∀ h : ℝ, 0 < h →
      C.normalizedVector h J = h • B.normalizedVector h J := by
  obtain ⟨B,_,_,he⟩ := divide_at_within (U := univ) hz (fun _ _ => univ_mem)
  exact ⟨B,he⟩

theorem subtract_divide_at (hf : ContDiff ℝ ∞ f)
    (he : ∀ᶠ I in 𝓝 x, ∀ y, C.onGraph I y = f I * D.onGraph I y) :
    ∃ B : W.Column, ∀ᶠ J in 𝓝 x, ∀ h : ℝ, 0 < h →
      C.normalizedVector h J - f J • D.normalizedVector h J =
      h • B.normalizedVector h J := by
  have hf' : ContDiff ℝ ∞ (fun p : ℝ × E d => f p.2) := hf.comp contDiff_snd
  have hz : ∀ᶠ I in 𝓝 x, ∀ y, (C.subtract D hf').onGraph I y = 0 := by
    filter_upwards [he] with I hh y
    rw [subtract_graph,hh,sub_self]
  obtain ⟨B,hb⟩ := divide_at hz
  refine ⟨B,?_⟩
  filter_upwards [hb] with J hJ h hh
  exact (subtract_vector C D hf' h J).symm.trans (hJ h hh)

end BerryTabor.Canonical.Window.Column
