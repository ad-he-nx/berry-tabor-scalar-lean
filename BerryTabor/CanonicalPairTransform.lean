module

public import BerryTabor.CanonicalWindow

@[expose] public section


/-! # Exact angular transform and leading density on a common patch -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} (W : Window F)

theorem Window.transform (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (ka : HasCompactSupport a) (kc : HasCompactSupport c)
    (sa : tsupport a ⊆ W.U) (sc : tsupport c ⊆ W.U) :
    ∃ b : Actions m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ h : ℝ, 0 < h → ∀ I J, pairing F.S t a c h I J =
        ((t:ℂ)*h)^m * angularIntegral b h I J) ∧
      (∀ y ∈ F.D, marker y ∈ W.chart.domain →
        b ((0,y.2,y.2),(F.z y).1) =
          W.chart.density ((0,y.2,y.2),(F.z y).1) •
            (conj (a (0,q (F.z y),y)) * c (0,q (F.z y),y))) := by
  obtain ⟨d,hd,kd,hv,hf,hg⟩ :=
    pair_supported (q := q) (p := p) (z := F.z) F.smooth F.pos ha hc ka kc
  have hh : tsupport (rotate d) ⊆ W.chart.domain := by
    refine (compact_join ka kc hv).trans (image_subset_iff.mpr ?_)
    exact fun _ hu => W.common ⟨sa hu.1,sc hu.2⟩
  obtain ⟨b,hb,kb,he,hu⟩ :=
    angular (q := q) (p := p) (z := F.z) (t := t) W.chart F.smooth hd kd hh
  refine ⟨b,hb,kb,fun h h' I J => ?_,fun y hy hx => ?_⟩
  · rw [hf h h',he]
  · rw [hu y hx (F.good _ hy),hg y (F.good _ hy)]
  
end BerryTabor.Canonical
