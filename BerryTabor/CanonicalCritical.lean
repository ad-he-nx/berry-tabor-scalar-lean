module

public import BerryTabor.CanonicalPhase

@[expose] public section


/-! # Exact critical set, regularity and canonical relation -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}
variable {S : V × V → ℝ}

theorem GeneratedAt.auxiliary_eq (h : GeneratedAt q p t z S y) (ht : t ≠ 0) (x : V) :
    auxiliary p t z (x,y) = t⁻¹ • (x - q (z y)) := by
  have he : q (z y) + t • p (z y) = y.1 := congrArg Prod.fst h.1.2.2.1
  change p (z y) - t⁻¹ • (y.1-x) = _
  rw [← he,smul_sub,smul_add,smul_sub,inv_smul_smul₀ ht]
  abel

theorem GeneratedAt.stationary (h : GeneratedAt q p t z S y) (ht : t ≠ 0) (x : V) :
    (∀ v : V, fderiv ℝ (phase S t) (x,y) (0,v,0) = 0) ↔ x = q (z y) := by
  have he (v : V) : fderiv ℝ (phase S t) (x,y) (0,v,0) =
      ⟪t⁻¹ • (x - q (z y)),v⟫ := by
    rw [h.differential,h.auxiliary_eq ht]
    simp
  simp_rw [he]
  refine ⟨fun hv => ?_,fun hx => by simp [hx]⟩
  have hz := inner_self_eq_zero.mp (hv (t⁻¹ • (x - q (z y))))
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (inv_ne_zero ht))


theorem GeneratedAt.graph (h : GeneratedAt q p t z S y) (ht : t ≠ 0)
    (u : V × V × V) :
    fderiv ℝ (phase S t) (q (z y),y) u =
      ⟪p (z y),u.1⟫ + ⟪(z y).1,u.2.2⟫ := by
  have he : auxiliary p t z (q (z y),y) = 0 := by rw [h.auxiliary_eq ht,sub_self,smul_zero]
  have hp : p (z y) = momentum t (q (z y),y) := sub_eq_zero.mp he
  rw [h.differential,he,← hp,inner_zero_left,add_zero]

theorem GeneratedAt.regular (h : GeneratedAt q p t z S y) (ht : t ≠ 0) (x : V) :
    Function.Surjective (fderiv ℝ (auxiliary p t z) (x,y)) := by
  have hc : ContDiffAt ℝ ∞ (auxiliary p t z) (x,y) :=
    ((h.1.2.1.2.1.comp y h.1.1).comp (x,y) contDiffAt_snd).sub
      ((contDiffAt_snd.fst.sub contDiffAt_fst).const_smul _)
  let i : V → V × V × V := fun x => (x,y)
  have hi : HasFDerivAt i (ContinuousLinearMap.inl ℝ V (V × V)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)

  have hd := HasFDerivAt.comp (f := i) x (hc.differentiableAt (by simp)).hasFDerivAt hi
  have he : auxiliary p t z ∘ i = fun x => t⁻¹ • (x-q (z y)) := funext (h.auxiliary_eq ht)
  rw [he] at hd
  have hu := hd.unique (((hasFDerivAt_id x).sub_const (q (z y))).const_smul t⁻¹)
  intro v
  refine ⟨(t • v,0),?_⟩
  have hm := DFunLike.congr_fun hu (t • v)
  exact hm.trans (inv_smul_smul₀ ht v)

end BerryTabor.Canonical

