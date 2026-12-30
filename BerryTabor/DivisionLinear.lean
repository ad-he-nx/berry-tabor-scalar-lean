module

public import BerryTabor.DivisionColumn

@[expose] public section


/-! # Smooth linear combinations and exact comparisons in one phase -/
noncomputable section
namespace BerryTabor.Canonical.Window.Column
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff

variable {d : ℕ} {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}
    {C D : W.Column} {U : Set (Input d)} {f : ℝ × E d → ℂ}

theorem integrable_wave (A : W.Column) (h : ℝ) (J x : E d) :
    Integrable (fun y : E d => Left.wave (phase G.S t) A.a h (y,J) x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have ha := A.smooth.continuous
    have hs := (smooth_phase G.smooth t).continuous
    unfold Left.wave Bilinear.oscillation
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact
      (A.compact.image (show Continuous (fun p : Input d => p.2.2.1) by fun_prop))
    intro y hy
    exact ⟨(h,x,y,J),subset_closure (left_ne_zero_of_mul hy),rfl⟩

theorem subtract_support (C D : W.Column) (f : ℝ × E d → ℂ) :
    tsupport (fun u : Input d => C.a u - f (u.1,u.2.2.2) * D.a u) ⊆
      tsupport C.a ∪ tsupport D.a := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro u hu
  by_contra hn
  have ha := image_eq_zero_of_notMem_tsupport (f := C.a) (x := u) fun h => hn (.inl h)
  have hb := image_eq_zero_of_notMem_tsupport (f := D.a) (x := u) fun h => hn (.inr h)
  exact hu (by simp [ha,hb])

def subtract (C D : W.Column) (hf : ContDiff ℝ ∞ f) : W.Column where
  a u := C.a u - f (u.1,u.2.2.2) * D.a u
  smooth := C.smooth.sub ((hf.comp (by fun_prop :
    ContDiff ℝ ∞ (fun u : Input d => (u.1,u.2.2.2)))).mul D.smooth)
  compact := (C.compact.union D.compact).of_isClosed_subset (isClosed_tsupport _)
    (subtract_support C D f)
  inside := (subtract_support C D f).trans (union_subset C.inside D.inside)

theorem subtract_graph (C D : W.Column) (hf : ContDiff ℝ ∞ f) (J y : E d) :
    (C.subtract D hf).onGraph J y = C.onGraph J y - f (0,J) * D.onGraph J y := by
  by_cases hy : (y,J) ∈ G.D <;> simp [onGraph,subtract,hy]

theorem subtract_vector (C D : W.Column) (hf : ContDiff ℝ ∞ f) (h : ℝ) (J : E d) :
    (C.subtract D hf).normalizedVector h J =
      C.normalizedVector h J - f (h,J) • D.normalizedVector h J := by
  have he (x : E d) : state G.S t (C.subtract D hf).a h J x =
      state G.S t C.a h J x - f (h,J) * state G.S t D.a h J x := by
    rw [state,state,state,← integral_const_mul,
      ← integral_sub (C.integrable_wave h J x) ((D.integrable_wave h J x).const_mul _)]
    apply integral_congr_ae
    filter_upwards with y
    simp [Left.wave,subtract,sub_mul,mul_assoc]
  apply Lp.ext
  filter_upwards [(C.subtract D hf).eval_ae h J,C.eval_ae h J,D.eval_ae h J,
    Lp.coeFn_sub (C.normalizedVector h J) (f (h,J) • D.normalizedVector h J),
    Lp.coeFn_smul (f (h,J)) (D.normalizedVector h J)] with x heq hc hd hu hv
  rw [heq,hu,Pi.sub_apply,hc,hv,Pi.smul_apply,hd,smul_eq_mul,he,mul_sub,mul_left_comm]

theorem subtract_divide (hf : ContDiff ℝ ∞ f)
    (he : ∀ I y, C.onGraph I y = f (0,I) * D.onGraph I y) :
    ∃ B : W.Column, ∀ h : ℝ, 0 < h → ∀ J,
      C.normalizedVector h J - f (h,J) • D.normalizedVector h J =
      h • B.normalizedVector h J := by
  have hz (I y) : (C.subtract D hf).onGraph I y = 0 := by
    rw [subtract_graph,he,sub_self]
  obtain ⟨B,hb⟩ := divide hz
  exact ⟨B,fun h hh J => (subtract_vector C D hf h J).symm.trans (hb h hh J)⟩

end BerryTabor.Canonical.Window.Column
