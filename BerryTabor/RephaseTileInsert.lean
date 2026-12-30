module

public import BerryTabor.RephaseTileExtend

@[expose] public section


/-! # Physical smooth-domain inclusion for localized characters -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


variable [T2Space M]

theorem smooth_place {z : Angle d → ℂ}
    (hz : ContDiff ℝ ∞ (z ∘ Angular.project)) :
    ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ (T.place z) := by
  let C := P.chart T.i
  intro u
  by_cases hs : u ∈ C.e.source
  · have ht := C.e.map_source hs
    have hc := C.smooth _ hs
    have hw : ContMDiffAt 𝓘(ℝ,E d) 𝓘(ℝ) ∞ C.wInv u := by
      have hb := (C.regular _ ht).inv (C.positive _ ht).ne'
      apply (hb.contMDiffAt.comp u hc).congr_of_eventuallyEq
      filter_upwards [C.e.open_source.mem_nhds hs] with x hx
      exact C.inv_mem hx
    have h₁ : ContDiff ℝ ∞ (fun x => (T.ρ.val x : ℂ) * z (torus x)) :=
      (Complex.ofRealCLM.contDiff.comp T.ρ.smooth).mul (hz.comp (coord d).contDiff)
    have h₂ : ContDiff ℝ ∞ (fun p : ℝ × E d => (p.1 : ℂ) *
        ((T.ρ.val p.2 : ℂ) * z (torus p.2))) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (h₁.comp contDiff_snd)
    exact h₂.contMDiff.contMDiffAt.comp u (hw.prodMk_space hc)
  let K := C.e.symm '' (tsupport T.ρ.val)
  have hk : IsClosed K := (T.ρ.compact.image_of_continuousOn
    (C.e.continuousOn_symm.mono (T.inner.trans T.outer))).isClosed
  have hn : u ∉ K := by
    rintro ⟨x,hx,rfl⟩
    exact hs (C.e.map_target (T.outer (T.inner hx)))
  apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [hk.isOpen_compl.eventually_mem hn] with x hx
  by_cases he : x ∈ C.e.source
  · have h₀ : T.ρ.val ((P.chart T.i).e x) = 0 := by
      by_contra hb
      exact hx ⟨C.e x,subset_closure hb,C.e.left_inv he⟩
    simp [place,h₀]
  exact T.place_out _ he

variable [BorelSpace M]
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

theorem inDomain {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} (hq : SmoothDomain m d Q) :
    ∀ᶠ h' : ℝ in 𝓝[>] 0, (T.coordinate h hv).InDomain (Q h') := by
  filter_upwards [hq] with t ht
  intro f hf n
  let z (x : Angle d) := (f.val x : ℂ) * mFourier n x
  have hz : ContDiff ℝ ∞ (z ∘ Angular.project) :=
    (Complex.ofRealCLM.contDiff.comp hf.1).mul (Windows.character_smooth n)
  have he : f.op volume (mFourierBasis n) =ᵐ[volume] z := by
    rw [coe_mFourierBasis]
    filter_upwards [f.op_apply (mFourierLp 2 n),coeFn_mFourierLp 2 n] with x hx hw
    rw [hx,hw]
  have ha := T.insert_ae h hv he
  have hm := (Lp.memLp _).ae_eq ha
  rw [← T.extends_op h hv f hf,
    show T.insert h hv (f.op volume (mFourierBasis n)) = hm.toLp (T.place z)
      from Lp.ext (ha.trans hm.coeFn_toLp.symm)]
  exact ht _ (T.smooth_place hz) hm


end Tile
end BerryTabor.Canonical.Unity

