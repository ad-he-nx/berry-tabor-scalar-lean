module

public import BerryTabor.CanonicalExtension

@[expose] public section


/-! # Kernel phase on configuration, input angle and two auxiliary variables -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}
variable {S : V × V → ℝ}

def kernel (S : V × V → ℝ) (t : ℝ) (u : (V × V) × V × V) :=
  phase S t (u.1.1,u.2) - ⟪u.1.2,u.2.2⟫

theorem smooth_phase (hs : ContDiff ℝ ∞ S) (t : ℝ) : ContDiff ℝ ∞ (phase S t) :=
  (hs.comp contDiff_snd).sub (contDiff_const.mul
    (((contDiff_fst.comp contDiff_snd).sub contDiff_fst).inner ℝ
      ((contDiff_fst.comp contDiff_snd).sub contDiff_fst)))

theorem smooth_kernel (hs : ContDiff ℝ ∞ S) (t : ℝ) : ContDiff ℝ ∞ (kernel S t) := by
  exact ((smooth_phase hs t).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
    ((contDiff_snd.comp contDiff_fst).inner ℝ (contDiff_snd.comp contDiff_snd))

theorem dk (hs : ContDiff ℝ ∞ S) {b : V × V} (t : ℝ) (y : V × V)
    (u : (V × V) × V × V) :
    fderiv ℝ (kernel S t) (b,y) u =
      fderiv ℝ (phase S t) (b.1,y) (u.1.1,u.2) -
      (⟪b.2,u.2.2⟫ + ⟪u.1.2,y.2⟫) := by
  have hc : ContDiff ℝ ∞ (phase S t) := smooth_phase hs t
  have hv := hasFDerivAt_fst (𝕜 := ℝ) (p := (b,y))
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := (b,y))
  let i (r : (V × V) × V × V) := (r.1.1,r.2)
  have he := ((hc.differentiable (by simp)) (i (b,y))).hasFDerivAt.comp (b,y)
    (hv.fst.prodMk hw)

  have hd := he.sub (hv.snd.inner ℝ hw.snd)
  rw [show fderiv ℝ (kernel S t) (b,y) = _ from hd.fderiv]
  rfl

theorem GeneratedAt.dk (h : GeneratedAt q p t z S y) (hs : ContDiff ℝ ∞ S)
    (ht : t ≠ 0) (b : V × V) (u : (V × V) × V × V) :
    fderiv ℝ (kernel S t) (b,y) u =
      ⟪momentum t (b.1,y),u.1.1⟫ - ⟪y.2,u.1.2⟫ +
      ⟪t⁻¹ • (b.1-q (z y)),u.2.1⟫ + ⟪(z y).1-b.2,u.2.2⟫ := by
  rw [Canonical.dk hs,h.differential,h.auxiliary_eq ht,inner_sub_left,real_inner_comm y.2 u.1.2]
  abel

def base (q : V × V → V) (z : V × V → V × V) (y : V × V) := (q (z y),(z y).1)

theorem GeneratedAt.relation (h : GeneratedAt q p t z S y) (hs : ContDiff ℝ ∞ S)
    (ht : t ≠ 0) (u : (V × V) × V × V) :
    fderiv ℝ (kernel S t) (base q z y,y) u = ⟪p (z y),u.1.1⟫ - ⟪y.2,u.1.2⟫ := by
  rw [Canonical.dk hs]
  simp only [base,h.graph ht,real_inner_comm y.2 u.1.2]
  abel

end BerryTabor.Canonical

