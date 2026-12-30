module

public import BerryTabor.CanonicalKernel
public import BerryTabor.RareCritical

@[expose] public section


/-! # The mixed derivative of a kernel phase in Euclidean coordinates -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Nonstationary (Variables)
open Critical (axis gradient Base)

variable {m : ℕ} (e : Variables m ≃L[ℝ] V × V)
variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}
variable {S : V × V → ℝ}

def scale (t : ℝ) : V × V →L[ℝ] V × V :=
  (t⁻¹ • ContinuousLinearMap.fst ℝ V V).prod (-(ContinuousLinearMap.snd ℝ V V))

def matrix (t : ℝ) : Variables m →L[ℝ] Fin m → ℝ :=
  ContinuousLinearMap.pi fun i => (pair.flip (e (axis i))).comp
    ((scale t).comp e.toContinuousLinearMap)

theorem matrix_apply (t : ℝ) (v : Variables m) (i : Fin m) :
    matrix e t v i = ⟪t⁻¹ • (e v).1,(e (axis i)).1⟫ + ⟪-(e v).2,(e (axis i)).2⟫ := rfl

theorem inj (ht : t ≠ 0) : Function.Injective (matrix e t) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  let w := scale t (e v)
  have he : ((pair w).comp e.toContinuousLinearMap).toLinearMap = 0 := by
    refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun i => ?_
    exact congrFun hv i
  have hh (u : V × V) : pair w u = 0 := by
    obtain ⟨a,rfl⟩ := e.surjective u
    exact DFunLike.congr_fun he a

  have h₁ : w.1 = 0 := by simpa [pair_apply] using hh (w.1,0)
  have h₂ : w.2 = 0 := by simpa [pair_apply] using hh (0,w.2)
  apply e.injective
  rw [map_zero]
  exact Prod.ext ((smul_eq_zero.mp (show t⁻¹ • (e v).1 = 0 from h₁)).resolve_left
    (inv_ne_zero ht)) (neg_eq_zero.mp h₂)

theorem surj (ht : t ≠ 0) : Function.Surjective (matrix e t) := by
  have hh : Module.finrank ℝ (Variables m) = Module.finrank ℝ (Fin m → ℝ) := by
    simp [Variables]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (matrix e t).toLinearMap) hh).mp (inj e ht)

def packed (S : V × V → ℝ) (t : ℝ) : Base m m → ℝ :=
  kernel S t ∘ (e.prodCongr e)

theorem smooth_packed (hs : ContDiff ℝ ∞ S) (t : ℝ) : ContDiff ℝ ∞ (packed e S t) :=
  (smooth_kernel hs t).comp (e.prodCongr e).contDiff

end BerryTabor.Canonical

