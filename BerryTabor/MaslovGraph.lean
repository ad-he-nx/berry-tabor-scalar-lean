module

public import BerryTabor.MaslovCoefficient
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section


/-!
# Continuity of the spectral angle through eigenvalue collisions

The graph chart of the Lagrangian Grassmannian is convex in the symmetric
slope K. Lift its squared determinant there, fixing value zero at K=0.
On each radial path the lift equals the explicit sum of principal arguments
by uniqueness of lifting. This avoids any regularity assumption on an
eigenbasis or an ordering of eigenvalues.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {t : ℝ} {u : ι → ℝ}

abbrev Symmetric (ι : Type*) := {K : Matrix ι ι ℝ // K.IsHermitian}

theorem graph_lagrangian (t : ℝ) (K : Symmetric ι) :
    Lagrangian (1 - t • K.val) K.val := by
  constructor
  · intro x hx hy
    simpa only [sub_mulVec, one_mulVec, smul_mulVec, hy, smul_zero, sub_zero] using hx
  · intro x y
    have he := K.property.star_dotProduct_mulVec_comm x y
    simp only [star_trivial] at he
    rw [dotProduct_comm y] at he
    rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
      sub_dotProduct, dotProduct_sub, he, smul_dotProduct, dotProduct_smul]

def graphPhase (t : ℝ) (K : Symmetric ι) := phase (graph_lagrangian t K)

theorem graphPhase_continuous (t : ℝ) : Continuous (graphPhase (ι := ι) t) :=
  continuous_phase (fun K => graph_lagrangian t K)
    (continuous_const.sub (continuous_subtype_val.const_smul t)) continuous_subtype_val

def zeroSlope (ι : Type*) : Symmetric ι := ⟨0, Matrix.isHermitian_zero⟩

theorem graphPhase_zero (t : ℝ) : graphPhase t (zeroSlope ι) = 1 := by
  apply Circle.ext
  change raw (1-t • (0 : Matrix ι ι ℝ)) 0 = (1:ℂ)
  have he : complexFrame (1:Matrix ι ι ℝ) 0 = 1 := by
    ext i j : 2
    by_cases h : i = j <;> simp [complexFrame, Matrix.one_apply, h]
  rw [smul_zero, sub_zero, raw, he, det_one, map_one, div_one]

structure GraphLift (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) where
  arg : Symmetric ι → ℝ
  continuous : Continuous arg
  zero : arg (zeroSlope ι) = 0
  projects : ∀ K, Circle.exp (arg K) = graphPhase t K

theorem graph_lift (t : ℝ) : Nonempty (GraphLift ι t) := by
  have hc : Convex ℝ {K : Matrix ι ι ℝ | K.IsHermitian} := by
    intro K hK L hL a b _ _ _
    exact ((show K.IsHermitian from hK).smul (IsSelfAdjoint.all a)).add
      ((show L.IsHermitian from hL).smul (IsSelfAdjoint.all b))
  have : ContractibleSpace (Symmetric ι) :=
    hc.contractibleSpace ⟨0, Matrix.isHermitian_zero⟩
  have : LocallyConvexSpace ℝ (Matrix ι ι ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (ι → ι → ℝ))
  have : LocallyPathConnectedSpace (Symmetric ι) := hc.locallyPathConnectedSpace _
  obtain ⟨f, ⟨hz, hf⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨graphPhase t, graphPhase_continuous t⟩ (zeroSlope ι) 0
    (Circle.exp_zero.trans (graphPhase_zero t).symm)
  exact ⟨⟨f, f.continuous, hz, fun x => congrFun hf x⟩⟩

theorem Normal.projection_self (N : Normal A B t u) : A + t • B = N.Q * N.R := by
  simpa only [sub_self, zero_mul, add_zero, diagonal_one, mul_one] using N.projection t

theorem Normal.slope_factor (N : Normal A B t u) (ht : (A+t • B).det ≠ 0) :
    slope A B t = N.Q * diagonal u * N.Q⁻¹ := by
  have hh : slope A B t * (A+t • B) = B :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr ht)
  have hk : slope A B t * (N.Q * N.R) = N.Q * diagonal u * N.R :=
    (congrArg (slope A B t * ·) N.projection_self.symm).trans (hh.trans N.momentum)
  rw [← mul_assoc] at hk
  have he := congrArg (· * N.R⁻¹) hk
  simp only [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr N.right)] at he
  rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr N.left)]

theorem Normal.radial (N : Normal A B t u) (ht : (A+t • B).det ≠ 0) (a : ℝ) :
    Nonempty (Normal (1 - t • (a • slope A B t)) (a • slope A B t) t (a • u)) := by
  have hQ := Matrix.mul_nonsing_inv N.Q (isUnit_iff_ne_zero.mpr N.left)
  have hb : a • slope A B t = N.Q * diagonal (a • u) * N.Q⁻¹ := by
    rw [N.slope_factor ht, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨⟨N.Q, N.Q⁻¹, N.left, Matrix.det_ne_zero_of_left_inverse hQ, ?_, hb⟩⟩
  have hd : diagonal (fun i => 1-t*(a • u) i) = 1 - t • diagonal (a • u) := by
    rw [← diagonal_smul, ← diagonal_one, diagonal_sub]
    rfl
  rw [hd, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, ← hb, hQ]

theorem factor_slit (t u : ℝ) : factor t u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, factor_im]
  by_cases hu : u = 0
  · left; simp [factor, hu]
  · exact Or.inr hu

omit [DecidableEq ι] in
theorem graphArg_continuous_ray (t : ℝ) (u : ι → ℝ) :
    Continuous (fun a : ℝ => graphArg t (a • u)) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun a : ℝ => factor t ((a • u) i)) := by
    simp only [factor, Pi.smul_apply, smul_eq_mul]
    fun_prop
  exact (Complex.continuousAt_arg (factor_slit t ((x • u) i))).comp (f := fun a : ℝ => factor t ((a • u) i)) hc.continuousAt

theorem GraphLift.spectral (G : GraphLift ι t) (N : Normal A B t u)
    (ht : (A+t • B).det ≠ 0) (hk : (slope A B t).IsHermitian) :
    G.arg ⟨slope A B t,hk⟩ = 2 * graphArg t u := by
  let f (a : ℝ) : Symmetric ι := ⟨a • slope A B t, hk.smul (IsSelfAdjoint.all a)⟩
  have cf : Continuous f := (continuous_id.smul continuous_const).subtype_mk _
  have he : (G.arg ∘ f) = fun a => 2 * graphArg t (a • u) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (G.continuous.comp cf) (continuous_const.mul (graphArg_continuous_ray t u)) _ 0
    · have h0 : f 0 = zeroSlope ι := Subtype.ext (zero_smul _ _)
      simp [Function.comp_apply, h0, G.zero, graphArg, factor]
    · ext1 a
      simp only [Function.comp_apply, G.projects]
      apply Circle.ext
      obtain ⟨R⟩ := N.radial ht a
      exact R.exponential.symm
  have h1 : f 1 = ⟨slope A B t,hk⟩ := Subtype.ext (one_smul _ _)
  simpa only [Function.comp_apply, h1, one_smul] using congrFun he 1

end BerryTabor.Canonical.Maslov
