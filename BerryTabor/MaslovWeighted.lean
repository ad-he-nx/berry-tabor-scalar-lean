module

public import BerryTabor.MaslovExpansion
public import BerryTabor.PhaseBridgeRecenter

@[expose] public section


/-!
# Weighted stationary phase on overlaps

Both columns use the same lift of the squared determinant. The normalized
expansion has a positive leading density and a real positive power of h.
The patches can have different centers and different positive shears.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Stationary Filter Topology PhaseBridge
open scoped Matrix ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {s t : ℝ} {q p : E d × E d → E d} {a b x u v : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Corrected (F : ℝ) : Prop :=
    ∃ D ∈ 𝓝 (0 : ((E d × E d) × Z) × E (d+d)), ∃ U ∈ 𝓝 (0 : (E d × E d) × Z),
    ∃ ρ : (E d × E d) × Z → ℝ,
      (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
        (ρ u)^2 * |(jac q p t (G.z (project q p t a + u.1))).det| =
          (s*t)^d * |(jac q p s (G.z (project q p t a + u.1))).det|) ∧
      ∀ A : ((E d × E d) × Z) × E (d+d) → ℂ, HasCompactSupport A → tsupport A ⊆ D →
      ContDiff ℝ ∞ A →
      ∃ b : ℕ → (E d × E d) × Z → ℂ, (∀ j, ContDiff ℝ ∞ (b j)) ∧
        (∀ u ∈ U, b 0 u = ρ u • A (u,0)) ∧
        ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ U, ∀ I : E d, ∀ h : ℝ, 0 < h →
          ‖(conj (unitWeight G F : ℂ) * (unitWeight H F : ℂ)) *
            (integral G H (Bilinear.split d) (Morse.slice A u) u.1 I h /
              oscillation h (residual G u.1 I)) / (h:ℂ)^d -
            ∑ j ∈ Finset.range k, (h:ℂ)^j * b j u‖ ≤ B * h^k

private theorem normalize {c p r x : ℂ} (e : c*p = r) (hr : r ≠ 0) : c*x/r = x/p := by
  have hp : p ≠ 0 := (mul_ne_zero_iff.mp (e.trans_ne hr)).2
  rw [div_eq_div_iff hr hp,←e]
  ring

variable [FiniteDimensional ℝ Z]

theorem corrected (F : ℝ) (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    Corrected G H Z F := by
  obtain ⟨D,hD,U,hU,σ,ρ,_,he,hρ,hk⟩ := expansion G H Z hs ha
  refine ⟨D,hD,U,hU,ρ,hρ,?_⟩
  intro A hA hd hs
  obtain ⟨b,hb,hb₀,hb'⟩ := hk A hA hd hs
  refine ⟨b,hb,hb₀,?_⟩
  intro k
  obtain ⟨B,hB,hrem⟩ := hb' k
  refine ⟨B,hB,?_⟩
  intro u hu I h hh
  rw [normalize (he F h hh) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))]
  exact hrem u hu I h hh

theorem corrected_overlap (G : Patch q p a t) (H : Patch q p b s)
    (hu : u ∈ G.D) (hv : v ∈ H.D) (hx : G.z u = x) (hy : H.z v = x)
    {S : E d × E d → ℝ} (hf : Deck.Aligned G S) (hg : Deck.Aligned H S) (F : ℝ) :
    Corrected (recenterAt G hu hx) (recenterAt H hv hy) Z F :=
  corrected _ _ Z F H.smooth (aligned_overlap G H hu hv hx hy hf hg)

end BerryTabor.Canonical.Maslov
