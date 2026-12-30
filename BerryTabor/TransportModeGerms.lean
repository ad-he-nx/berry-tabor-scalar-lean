module

public import BerryTabor.RarePolarScalar

@[expose] public section


/-! # Recovering the real prescribed symbol from its angular modes -/
noncomputable section
namespace BerryTabor.Polar
open Filter Set Topology IntegralActions Symbol Toroidal Angular UnitAddTorus MeasureTheory
open Rare.Box (Label)
open scoped ContDiff

local instance instTransportModeGermsSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instTransportModeGermsProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d k N : ℕ} {O : Set (Space d)} {x : Space d}

theorem prescribed_continuous (p : OpenPrescription O k) (H H₀ : Space d → ℝ)
    (hx : x ∈ O) (i : ℕ) : Continuous (rawAmplitude p H H₀ i x) := by
  rw [rawAmplitude]
  split
  · exact continuous_const
  have hq := (project_open d).isQuotientMap (project_continuous d) (project_surjective d)
  apply hq.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro t
  have ho : IsOpen {v : Angular.Input d k × Rare.Box.Point d | v.1.1 ∈ O} :=
    p.opened.preimage (continuous_fst.comp continuous_fst)
  have he := (p.smooth i).continuousOn.continuousAt (ho.mem_nhds
    (show (Angular.jet k (fun _ => H) () x,t) ∈ _ from hx))
  exact he.comp (continuousAt_const.prodMk_nhds continuousAt_id)

theorem modes_determine {f g : Space d → Angle d → ℝ}
    (hf : Continuous (f x)) (hg : Continuous (g x))
    (h : modes f () x = modes g () x) : f x = g x := by
  have hh : (fun t => (f x t : ℂ)) = fun t => (g x t : ℂ) := by
    apply fourier_unique (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg)
    intro w
    have hu := congrFun h (integerAction d w)
    rw [modes_apply,modes_apply,label_integerAction] at hu
    exact hu
  exact funext fun t => Complex.ofReal_injective (congrFun hh t)

variable {a : Amplitudes d} {c : Series d} {i : ℕ}

theorem mode_unit (ha : Regular (a 0)) (hc : coefficients N a = c)
    (hn : 0 < N) (hu : c 0 () x = modes (1 : Space d → Angle d → ℝ) () x) :
    a 0 x = 1 := by
  rw [← hc,coefficients,truncate,ite_eq_left hn] at hu
  exact modes_determine (ha.angular x) continuous_const hu

theorem mode_recover (p : OpenPrescription O k) (H H₀ : Space d → ℝ) (hx : x ∈ O)
    (ha : Regular (a i)) (hc : coefficients N a = c) (hn : i < N)
    (hu : ∀ᶠ y in 𝓝 x, c i () y = modes (rawAmplitude p H H₀ i) () y) :
    a i =ᶠ[𝓝 x] rawAmplitude p H H₀ i := by
  filter_upwards [hu,p.opened.mem_nhds hx] with y hy hO
  rw [← hc,coefficients,truncate,ite_eq_left hn] at hy
  exact modes_determine (ha.angular y) (prescribed_continuous p H H₀ hO i) hy

end BerryTabor.Polar
