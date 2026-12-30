module

public import BerryTabor.UnityLiouville
public import BerryTabor.UnityEnergy

@[expose] public section


/-!
# Normalization by the physical action integrals

The only period check is on one fibre of the original action map.
It uses the integral of the physical tautological form on each positive
basis cycle of the unit-period angle torus.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}

namespace ActionCoordinates
variable (A : ActionCoordinates P D) [Fintype J] (R : Rack P J)


def Normalized (x₀ J₀ : E d) : Prop :=
  ∀ i, cycleIntegral A.tautological x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = J₀ i

variable [CompactSpace M] [NeZero d]

theorem tautological_split (x : Cover D) (v : E d × E d) :
    A.tautological x.val v = (A.configured R).form x.val v + ⟪x.val.2,v.1⟫ := by
  obtain ⟨i,hi⟩ := A.covers R (projectBase x)
  rw [A.tautological_eq (R.member (A.stays R hi)),
    (A.configured R).form_eq (x := x) (i := i) hi, liouville_apply]
  exact (sub_add_cancel _ _).symm

theorem period (x₀ J₀ : E d) (h₀ : J₀ ∈ D) (z : Label d) :
    cycleIntegral A.tautological x₀ J₀ z =
      cycleIntegral (A.configured R).form x₀ J₀ z + ⟪J₀,(integerAction d z : E d)⟫ := by
  let v : E d := integerAction d z
  let g (t : ℝ) : E d × E d := (x₀ + t • v, J₀)
  have hg (t : ℝ) : g t ∈ univ ×ˢ D := ⟨mem_univ _,h₀⟩
  have hc : Continuous ((A.configured R).form ∘ g) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ((A.configured R).form_smooth ⟨g t,hg t⟩).continuousAt.comp (f := g)
      ((by unfold g; fun_prop : Continuous g).continuousAt)
  have he : (fun t => A.tautological (g t) (v,0)) =
      (fun t => (A.configured R).form (g t) (v,0) + ⟪J₀,v⟫) := by
    funext t
    exact A.tautological_split R ⟨g t,hg t⟩ (v,0)
  have hi : IntervalIntegrable (fun t => (A.configured R).form (g t) (v,0)) volume 0 1 :=
    (hc.clm_apply continuous_const).intervalIntegrable _ _
  change (∫ t in (0:ℝ)..1, A.tautological (g t) (v,0)) =
    (∫ t in (0:ℝ)..1, (A.configured R).form (g t) (v,0)) + ⟪J₀,v⟫
  rw [he,intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const]
  simp

omit [NeZero d] in
theorem basis_pair (v : E d) (i : Fin d) :
    ⟪v,(integerAction d (Pi.basisFun ℤ (Fin d) i) : E d)⟫ = v i := by
  rw [PiLp.inner_apply]
  have he (j : Fin d) :
      (integerAction d (Pi.basisFun ℤ (Fin d) i) : E d) j =
        (((Pi.basisFun ℤ (Fin d) i) j : ℤ) : ℝ) :=
    congrFun (integerAction_coord d _) j
  simp only [Real.inner_apply,he]
  simp [Pi.basisFun_apply,Pi.single_apply]

theorem periods_zero {x₀ J₀ : E d} (h₀ : J₀ ∈ D) (hz : A.Normalized x₀ J₀) (i : Fin d) :
    cycleIntegral (A.configured R).form x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0 := by
  have he := hz i
  rw [A.period R _ _ h₀,basis_pair] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

theorem selection {K O : Set (E d)} (hc : Convex ℝ D)
    {x₀ J₀ : E d} (h₀ : J₀ ∈ D) (hz : A.Normalized x₀ J₀)
    (hK : IsCompact K) (hk : K ⊆ D) (ho : D ⊆ O) :
    Nonempty (Selection (A.configured R) K O) :=
  Unity.select (A.configured R) hc x₀ J₀ h₀ (A.periods_zero R h₀ hz) hK hk ho

end ActionCoordinates
end BerryTabor.Canonical.Unity
