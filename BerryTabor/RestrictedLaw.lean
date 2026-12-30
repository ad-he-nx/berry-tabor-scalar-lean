module

public import BerryTabor.SubintervalTransfer
public import BerryTabor.Subwindow

@[expose] public section


/-! # The eigenvalue process for any fixed positive-length subinterval of origins -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open scoped ENNReal Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b c e u v : ℝ} {Y : ℝ → Spectrum} {d : ℕ}

namespace PhaseWindow
variable (V : PhaseWindow μ H a b) (hν : V.band.ν ≪ volume)



variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {P : ℝ → G →ₗ.[ℂ] G}

include hν in
theorem restricted (hd : 0 < d) (hu : u < v)
    (hl : phaseSublevel μ H a ≤ u) (hr : v ≤ phaseSublevel μ H b)
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h))
    (h : ∀ c e (L : PhaseWindow μ H c e), Icc c e ⊆ Icc a b →
      ∃ hν' : L.band.ν ≪ volume, ∀ Z : ℝ → Spectrum,
        (∀ᶠ r : ℝ in 𝓝[>] 0, Enumerates (P r) (Icc c e) (Z r)) →
        Tendsto (fun r => L.absoluteLaw hν' (Z r) (r^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Tendsto (fun r => intervalLaw (phaseSublevel μ H) hu (Y r) (r^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  obtain ⟨c,hc,rfl⟩ := V.reach hν ⟨hl,hu.le.trans hr⟩
  obtain ⟨e,he,rfl⟩ := V.reach hν ⟨hl.trans hu.le,hr⟩
  have hs : Icc c e ⊆ Icc a b := Icc_subset_Icc hc.1 he.2
  obtain ⟨ha,hp⟩ := h c e (V.subwindow hν hc he hu) hs

  exact portion_transfer hd (V.mono hν) hc he hu (hY.mono fun _ hy => hy.1)
    (hp (fun r => (Y r).portion (Icc c e)) (hY.mono fun _ hy => Spectrum.portion_read hy hs))

end PhaseWindow
end BerryTabor
