module

public import BerryTabor.CanonicalForm
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section


/-! # Closedness and exactness of the one-form in mixed coordinates -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}

theorem InverseAt.closed (h : InverseAt q p t z y) (u v : V × V) :
    fderiv ℝ (form p z) y u v = fderiv ℝ (form p z) y v u := by
  let A := fderiv ℝ q (z y)
  let B := fderiv ℝ p (z y)
  let Z := fderiv ℝ z y
  have he (v) : (A (Z v) + t • B (Z v),(Z v).2) = v := h.2.2.2 v
  have hg (u v : V × V) : fderiv ℝ (form p z) y u v =
      ⟪B (Z u),A (Z v)⟫ + t * ⟪B (Z u),B (Z v)⟫ + ⟪(Z u).1,(Z v).2⟫ := by
    rw [h.dual,← congrArg Prod.fst (he v),← congrArg Prod.snd (he v)]
    simp only [inner_add_right,real_inner_smul_right]
    rfl
  have hs : ⟪A (Z u),B (Z v)⟫ - ⟪B (Z u),A (Z v)⟫ =
    ⟪(Z u).1,(Z v).2⟫ - ⟪(Z u).2,(Z v).1⟫ := h.2.1.2.2 _ _

  rw [hg,hg,real_inner_comm (A (Z u)) (B (Z v)),
    real_inner_comm (B (Z u)) (B (Z v)),real_inner_comm (Z u).2 (Z v).1]
  linarith

theorem primitive (h : ∀ᶠ u in 𝓝 y, InverseAt q p t z u) :
    ∃ S : V × V → ℝ, ∀ᶠ u in 𝓝 y,
      ContDiffAt ℝ ∞ S u ∧ HasFDerivAt S (form p z u) u := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have hc : ∀ u ∈ ball y r, InverseAt q p t z u := fun _ hu => hb hu
  obtain ⟨S,hS⟩ := (convex_ball y r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    («ω» := form p z) isOpen_ball
    (fun u hu => ((hc u hu).smooth.differentiableAt (by simp)).differentiableWithinAt)
    (fun u hu => (hc u hu).closed)
  refine ⟨S,?_⟩
  filter_upwards [ball_mem_nhds y hr] with u hu
  refine ⟨contDiffAt_infty.mpr (fun n => ?_),hS u hu⟩
  have hn : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) S u :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨form p z,
      ⟨_,isOpen_ball.mem_nhds hu,hS⟩,contDiffAt_infty.mp (hc u hu).smooth n⟩
  exact hn.of_le (le_self_add)

end BerryTabor.Canonical
