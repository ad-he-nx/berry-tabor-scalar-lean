module

public import BerryTabor.JetFormula
public import BerryTabor.UnityFamily

@[expose] public section


/-! # Putting all the cut symbols in a common space of tests -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal
open Maslov Maslov.Geometry Calibration Calibration.Configurations Transport Transport.Test
open scoped Distributions ContDiff
open Angular Division
variable {d n k : ℕ} {T : Type*}

structure Pack (d k : ℕ) (T : Type*) where
  actual : T → Left.Data d → ℂ
  models : Angular.Input d k → Left.Data d → ℂ
  regular : ∀ t, ContDiff ℝ ∞ (actual t)
  smooth : ContDiff ℝ ∞ (fun w : Angular.Input d k × Left.Data d => models w.1 w.2)
  compact : ∃ K : Set (Left.Data d), IsCompact K ∧
    ∀ z ∉ K, (∀ t, actual t z = 0) ∧ (∀ v, models v z = 0)

namespace Pack
variable (f : Fin n → Pack d k T)

def region : TopologicalSpace.Compacts (Left.Data d) :=
  ⟨⋃ i, (f i).compact.choose,isCompact_iUnion fun i => (f i).compact.choose_spec.1⟩

def exactSymbol (t : T) : Symbols n (region f) :=
  ⟨fun z i => (f i).actual t z,contDiff_pi.mpr fun i => (f i).regular t,by
    intro z hz
    funext i
    exact ((f i).compact.choose_spec.2 z (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))).1 t⟩

def testSymbol (v : Angular.Input d k) : Symbols n (region f) :=
  ⟨fun z i => (f i).models v z,contDiff_pi.mpr fun i =>
    (f i).smooth.comp (contDiff_const.prodMk contDiff_id),by
    intro z hz
    funext i
    exact ((f i).compact.choose_spec.2 z (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))).2 v⟩

theorem smooth_tests : TestSpace.Smooth (testSymbol f) := contDiff_pi.mpr fun i => (f i).smooth

end Pack

structure Models (b : T → Plane.Spatial d) (k : ℕ) where
  model : Angular.Input d k → Plane.Spatial d
  smooth : ContDiff ℝ ∞
    (fun w : Angular.Input d k × Left.Data d => (model w.1).val w.2)
  compact : ∃ K : Set (E d), IsCompact K ∧ ∀ h x ξ, x ∉ K →
    (∀ t, (b t).val (h,x,ξ) = 0) ∧ (∀ v, (model v).val (h,x,ξ) = 0)

namespace Models
variable {b : T → Plane.Spatial d} (a : Models b k)
    {K : Set (E d × E d)} {O : Set (E d)} (G : Grid K O)

def pack : Pack d k T where
  actual t := G.output (b t)
  models v := G.output (a.model v)
  regular t := (b t).smooth_cut G.χ G.τ
  smooth := (Complex.ofRealCLM.contDiff.comp
    ((G.χ.smooth.comp (contDiff_fst.comp contDiff_snd)).mul
      (G.τ.smooth.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))).mul a.smooth
  compact := by
    obtain ⟨D,hD,ha⟩ := a.compact
    refine ⟨_,G.χ.compact.prod (hD.prod G.τ.compact),?_⟩
    rintro ⟨h,x,ξ⟩ hz
    by_cases hw : h ∈ tsupport G.χ.val
    · by_cases hp : ξ ∈ tsupport G.τ.val
      · have hb := ha h x ξ (fun h' => hz ⟨hw,h',hp⟩)
        simp only [Grid.output,Plane.Spatial.cut,hb.1,hb.2,mul_zero,implies_true,and_self]
      have hτ : G.τ.val ξ = 0 := by_contra fun hn => hp (subset_closure hn)
      simp [Grid.output,Plane.Spatial.cut,hτ]
    have hχ : G.χ.val h = 0 := by_contra fun hn => hw (subset_closure hn)
    simp [Grid.output,Plane.Spatial.cut,hχ]

theorem flat {t : T} {v : Angular.Input d k} {z : Left.Data d}
    (hv : Flat n ((a.model v).val - (b t).val) z) :
    Flat n ((a.pack G).models v - (a.pack G).actual t) z := by
  let c (w : Left.Data d) := ((G.χ.val w.1 * G.τ.val w.2.2 : ℝ) : ℂ)
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp
    ((G.χ.smooth.comp contDiff_fst).mul (G.τ.smooth.comp (contDiff_snd.comp contDiff_snd)))
  convert hv.cmul ((a.model v).smooth.sub (b t).smooth) hc using 1
  funext w
  simp only [Pi.sub_apply,pack,Grid.output,Plane.Spatial.cut,c]
  ring

end Models
end BerryTabor.Canonical.Unity
