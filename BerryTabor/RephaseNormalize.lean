module

public import BerryTabor.RephaseOrigin

@[expose] public section


/-! # The action origins fixed by physical cycle integrals -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    (A : ActionCoordinates P D) {v : E d}
    (ho : IsOpen D') (hs : ∀ a ∈ D', a + v ∈ D)

theorem moved_tautological (x : Cover D') :
    (A.moved ho hs).tautological x.val = A.tautological (movedCover hs x).val := by
  obtain ⟨i,hi⟩ := P.cover (A.base (projectBase (movedCover hs x)))
  have hj : (A.moved ho hs).base (projectBase x) ∈ (P.chart i).e.source := by
    rw [← moved_projection] at hi
    exact hi
  have hc := A.canonical i (movedCover hs x) hi
  have hq : fderiv ℝ ((A.moved ho hs).q i) x.val = fderiv ℝ (A.q i) (movedCover hs x).val :=
    (moved_smooth ho hs _ x hc.1).2
  have hp : (A.moved ho hs).p i x.val = A.p i (movedCover hs x).val :=
    (moved_germ ho hs (P.momentum i ∘ A.phase) x).eq_of_nhds
  rw [(A.moved ho hs).tautological_eq hj,A.tautological_eq hi,localForm,localForm,hq,hp]

def originActions (a : E d) : E d :=
  (coord d).symm fun i => cycleIntegral A.tautological 0 a (Pi.basisFun ℤ (Fin d) i)

theorem moved_normalized {a : E d} (ha : a ∈ D')
    (hh : a = A.originActions (a + v)) : (A.moved ho hs).Normalized 0 a := by
  intro i
  have hm (t : E d) : (A.moved ho hs).tautological (t,a) = A.tautological (t,a+v) := by
    have hu := A.moved_tautological ho hs ⟨(t,a),mem_univ _,ha⟩
    change _ = A.tautological ((t,a) + (0,v)) at hu
    rwa [Prod.mk_add_mk,add_zero] at hu
  have hk : cycleIntegral (A.moved ho hs).tautological 0 a (Pi.basisFun ℤ (Fin d) i) =
      cycleIntegral A.tautological 0 (a + v) (Pi.basisFun ℤ (Fin d) i) := by
    simp only [cycleIntegral,hm]
  exact hk.trans (congrArg (fun u : E d => u i) hh.symm)

end BerryTabor.Canonical.Unity.ActionCoordinates
