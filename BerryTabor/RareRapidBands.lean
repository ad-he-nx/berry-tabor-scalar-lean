module

public import BerryTabor.MatchingWaveDiscrete

@[expose] public section


/-! # The band readout of the physical operator with arbitrary eigenvalue labels -/

open Filter MeasureTheory Set Topology
open scoped Classical

noncomputable section

namespace BerryTabor.Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Only h for which a discrete basis exists are used. The empty
fallback makes the family defined everywhere. -/
def physicalBand (P : Y →ₗ.[ℂ] Y) (a b : ℝ) : SpectralBand :=
  if h : Nonempty (DiscreteBasis P) then h.some.band a b
  else ⟨Empty,Empty.elim,Icc a b,∅,fun x => nomatch x⟩

theorem physicalBand_interval (P : Y →ₗ.[ℂ] Y) (a b : ℝ) :
    (physicalBand P a b).J = Icc a b := by
  unfold physicalBand
  split <;> rfl

theorem physicalBand_enumerates [CompleteSpace Y] {P : Y →ₗ.[ℂ] Y} (a b : ℝ)
    (hs : IsSelfAdjoint P) (hd : Nonempty (DiscreteBasis P)) :
    Enumerates P (Icc a b) (physicalBand P a b).read := by
  rw [physicalBand,dite_eq_left hd]
  exact hd.some.enumerates a b hs

def DiscreteFamily [CompleteSpace Y] (P : ℝ → Y →ₗ.[ℂ] Y) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h) ∧ Nonempty (DiscreteBasis (P h))

def bands (P : ℝ → Y →ₗ.[ℂ] Y) (a b : ℝ) (h : ℝ) := physicalBand (P h) a b

variable [CompleteSpace Y] {P : ℝ → Y →ₗ.[ℂ] Y} {a b : ℝ}

theorem DiscreteFamily.read (h : DiscreteFamily P) (a b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Enumerates (P t) (Icc a b) (bands P a b t).read :=
  h.mono fun _ ht => physicalBand_enumerates a b ht.1 ht.2

theorem DiscreteFamily.multiplicity (h : DiscreteFamily P) {Z : ℝ → Spectrum}
    (hz : ∀ᶠ t : ℝ in 𝓝[>] 0, Enumerates (P t) (Icc a b) (Z t)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, (bands P a b t).read.multiplicity e = (Z t).multiplicity e :=
  ((h.read a b).and hz).mono fun _ ht => ht.1.unique ht.2

end BerryTabor.Toroidal
