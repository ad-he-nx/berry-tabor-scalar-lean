module

public import BerryTabor.ConcentrationClassicalOrder

@[expose] public section


/-!
# Elliptic classical symbols with ordinary estimates at infinity

All assumptions here are on scalar functions, their angular derivatives,
and the two-sided growth of H outside a ball. No operator estimates or
auxiliary weight appear in the statement.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Prescription

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff

variable {d n k : ℕ} {m : ℝ} {H : Batch.FunctionSpace d}

/-- Angular derivatives of the fixed coefficients have order at most m. -/
def Estimates (A : Prescription d k) (H : Batch.FunctionSpace d) (m : ℝ) :=
  ∀ i N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y, ‖iteratedFDeriv ℝ N (A.eval H i x ∘ project) y‖ ≤ C * growthRate m (coord d x)

/-- A finite classical expansion with a uniform angular remainder.
The symbol p denotes the lower part, so the full symbol is H + p. -/
def Expansion (A : Prescription d k) (H : Batch.FunctionSpace d) (m : ℝ)
    (p : AngularFamily d) :=
  ∃ r : AngularFamily d, p =ᶠ[𝓝[>] (0:ℝ)] A.amplitude H r ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, ContDiff ℝ ∞ (r h x ∘ project)) ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x y, ‖iteratedFDeriv ℝ N (r h x ∘ project) y‖ ≤ C * growthRate m (coord d x))

theorem Estimates.weight {A : Prescription d k} (ha : A.Estimates H m) (he : Elliptic H m) :
    ∃ W : Weight H, A.Growth W ∧ ∀ p : AngularFamily d,
      A.Expansion H m p → A.ClassicalSymbol W p := by
  obtain ⟨W,B,hB,hb⟩ := he.weight
  refine ⟨W,?_,?_⟩
  · intro i N
    obtain ⟨C,hC,hc⟩ := ha i N
    refine ⟨C*B,by positivity,fun x y => ?_⟩
    rw [mul_assoc]
    exact (hc x y).trans (mul_le_mul_of_nonneg_left (hb x) hC)
  rintro p ⟨r,hp,hs,hr⟩
  refine ⟨r,⟨hs,?_⟩,hp⟩
  intro N
  obtain ⟨C,hC,hc⟩ := hr N
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hc] with h hh
  intro x y
  rw [mul_assoc]
  exact (hh x y).trans (mul_le_mul_of_nonneg_left (hb x) hC)

/-- Elliptic torus law for a classical symbol of any positive real order.
The quantization rule is fixed before the choice of H. Only the principal
symbol must be independent of angle. All h-dependent twists and all fixed
positive-length unfolded subintervals are admitted simultaneously. -/
theorem elliptic_poisson {U : Set (Point (n+2))} (A : Prescription (n+2) k) (hU : IsOpen U) :
    Prevalent (Cube.shiftOn U) (fun H =>
      (∀ᵐ x ∂volume.restrict U, Jets.Regular H.val x) ∧
      (∀ m : ℝ, Elliptic H m → A.Estimates H m → ∀ a b
        (V : PhaseWindow volume H.val a b), H.val ⁻¹' Icc a b ⊆ U →
        ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
          ∀ p : AngularFamily (n+2), A.Expansion H m p →
            (∀ᶠ h : ℝ in 𝓝[>] 0, ∃! P : Wave (n+2), Weyl H p θ h P) ∧
            ∀ P : ℝ → Wave (n+2), (∀ᶠ h : ℝ in 𝓝[>] 0, Weyl H p θ h (P h)) →
              (∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (DiscreteBasis (P h))) ∧
              (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (X h)) ∧
              AllOrigins volume H.val U P (n+2) ∧
              ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
                Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
                  (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.classical_poisson hU
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro m he ha a b V hw
  obtain ⟨W,hg,hc⟩ := ha.weight he
  obtain ⟨hν,hl⟩ := (hp H hH).2 W hg he.sublevels a b V hw
  exact ⟨hν,fun θ p hq => hl θ p (hc p hq)⟩

end BerryTabor.Toroidal.Angular.Prescription
