module

public import BerryTabor.CanonicalClosed

@[expose] public section


/-! # A real generating phase with unconstrained configuration projection -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}

def GeneratedAt (q p : V × V → V) (t : ℝ) (z : V × V → V × V)
    (S : V × V → ℝ) (y : V × V) :=
  InverseAt q p t z y ∧ ContDiffAt ℝ ∞ S y ∧ HasFDerivAt S (form p z y) y

def phase (S : V × V → ℝ) (t : ℝ) (r : V × V × V) :=
  S r.2 - (2*t)⁻¹ * ⟪r.2.1-r.1,r.2.1-r.1⟫

def momentum (t : ℝ) (r : V × V × V) := t⁻¹ • (r.2.1-r.1)

def auxiliary (p : V × V → V) (t : ℝ) (z : V × V → V × V) (r : V × V × V) :=
  p (z r.2) - momentum t r

variable {S : V × V → ℝ}

theorem GeneratedAt.smooth (h : GeneratedAt q p t z S y) (x : V) :
    ContDiffAt ℝ ∞ (phase S t) (x,y) := by
  apply (h.2.1.comp (x,y) contDiffAt_snd).sub
  apply contDiffAt_const.mul
  exact (contDiffAt_snd.fst.sub contDiffAt_fst).inner ℝ
    (contDiffAt_snd.fst.sub contDiffAt_fst)


theorem GeneratedAt.differential (h : GeneratedAt q p t z S y) (x : V)
    (u : V × V × V) :
    fderiv ℝ (phase S t) (x,y) u =
      ⟪momentum t (x,y),u.1⟫ + ⟪auxiliary p t z (x,y),u.2.1⟫ + ⟪(z y).1,u.2.2⟫ := by
  have hd := HasFDerivAt.comp (f := Prod.snd) (x,y) h.2.2 (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
  have he := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y))).fst.sub hasFDerivAt_fst
  have hh := hd.sub ((he.inner ℝ he).const_mul ((2*t)⁻¹))
  rw [show fderiv ℝ (phase S t) (x,y) = _ from hh.fderiv]
  change ⟪p (z y),u.2.1⟫ + ⟪(z y).1,u.2.2⟫ - (2*t)⁻¹ *
    (⟪y.1-x,u.2.1-u.1⟫ + ⟪u.2.1-u.1,y.1-x⟫) = _
  rw [real_inner_comm (y.1-x) (u.2.1-u.1)]
  simp only [auxiliary,momentum,inner_sub_left,inner_sub_right,real_inner_smul_left,
    mul_inv_rev]
  ring

end BerryTabor.Canonical
