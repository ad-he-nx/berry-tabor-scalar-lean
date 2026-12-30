module

public import BerryTabor.UnityPeriods

@[expose] public section


/-! # Inserting smooth compact tests into a global smooth domain -/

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


def SmoothDomain (m : Measure M) (d : ℕ) [ChartedSpace (E d) M]
    (Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u : M → ℂ, ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ u →
    ∀ hu : MemLp u 2 m, hu.toLp u ∈ (Q h).domain

namespace Rack.Cut
variable [Fintype J] {R : Rack P J} {i : J} (C : R.Cut i)

def place (v : E d → ℂ) (u : M) : ℂ :=
  (C.cut.val u : ℂ) * (((R.chart i).wInv u : ℂ) * v ((R.chart i).e u))

theorem smooth_place {v : E d → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ (C.place v) := by
  intro u
  by_cases hu : u ∈ tsupport C.cut.val
  · have hs := R.member (C.support hu)
    have ht := (R.chart i).e.map_source hs
    have hc := (R.chart i).smooth _ hs
    have hw : ContMDiffAt 𝓘(ℝ,E d) 𝓘(ℝ) ∞ (R.chart i).wInv u := by
      have hb := ((R.chart i).regular _ ht).inv ((R.chart i).positive _ ht).ne'
      apply (hb.contMDiffAt.comp u hc).congr_of_eventuallyEq
      filter_upwards [(R.chart i).e.open_source.mem_nhds hs] with x hx
      exact (R.chart i).inv_mem hx
    have ht : ContDiff ℝ ∞ (fun z : ℝ × E d => (z.1 : ℂ) * v z.2) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hv.comp contDiff_snd)
    have h := ht.contMDiff.contMDiffAt.comp u (hw.prodMk_space hc)
    have hu' : ContDiff ℝ ∞ (fun z : ℝ × ℂ => (z.1 : ℂ) * z.2) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
    exact hu'.contMDiff.contMDiffAt.comp u ((C.smooth u).prodMk_space h)
  apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu] with x hx
  simp [place,show C.cut.val x = 0 from hx]

variable [BorelSpace M]

theorem place_ae {v : E d → ℂ} (hv : MemLp v 2 volume) :
    C.source.insert (hv.toLp v) =ᵐ[m] C.place v := by
  filter_upwards [C.source.insert_apply (hv.toLp v),
    C.source.inverse.ae_local hv.coeFn_toLp] with u hu hx
  rw [hu]
  by_cases ht : C.source.inverse.amplitude u = 0
  · have he : (R.chart i).wInv u = 0 := ht
    simp [place,ht,he]
  rw [hx ht]
  rfl

theorem domain {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} (h : SmoothDomain m d Q) :
    C.source.domain Q := by
  filter_upwards [h] with t ht
  intro v hv _ hm
  let u := C.source.insert (hm.toLp v)
  have he : u =ᵐ[m] C.place v := C.place_ae hm
  have ha := (Lp.memLp u).ae_eq he
  rw [show C.source.insert (hm.toLp v) = ha.toLp (C.place v) from
    Lp.ext (he.trans ha.coeFn_toLp.symm)]
  exact ht _ (C.smooth_place hv) ha

end Rack.Cut
end BerryTabor.Canonical.Unity
