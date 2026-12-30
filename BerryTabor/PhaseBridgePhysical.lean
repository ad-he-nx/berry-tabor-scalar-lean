module

public import BerryTabor.PhaseBridgeStationary
public import BerryTabor.PhaseBridgePush

@[expose] public section


/-!
# Mixed expansion in the original physical variables

The transverse motion is integrated out. The remaining oscillation is
the difference of the *first* generating function at the two actions.
The statement quantifies over smooth local amplitudes before the change
of variables and records the exact absolute Jacobian.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def PhysicalExpansion : Prop :=
  ∃ D ∈ 𝓝 ((0 : Parameter d Z),center q p s a), ∃ U ∈ 𝓝 (0 : Parameter d Z),
  ∃ (σ : Fin (d+d) → ℝ) (ρ : Parameter d Z → ℝ),
    (∀ i, σ i = -1 ∨ σ i = 1) ∧
    (RegularPath q p a s t → ∀ h : ℝ, 0 < h → prefactor (width σ h) = (h:ℂ)^d) ∧
    (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
      let x := G.z (project q p t a + u.1)
      ρ u ^ 2 * |(jac q p t x).det| = (s*t)^d * |(jac q p s x).det|) ∧
    ∀ A : Parameter d Z × (E d × E d) → ℂ, tsupport A ⊆ D → ContDiff ℝ ∞ A →
    ∃ b : ℕ → Parameter d Z → ℂ, (∀ j, ContDiff ℝ ∞ (b j)) ∧
      (∀ u ∈ U, b 0 u = ρ u • A (u,point G s u.1)) ∧
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ U, ∀ I : E d, ∀ h : ℝ, 0 < h →
        ‖physical G H (Morse.slice A u) u.1 I h /
          oscillation h (residual G u.1 I) / prefactor (width σ h) -
          ∑ j ∈ Finset.range k, (h:ℂ)^j * b j u‖ ≤ B * h^k

theorem physical_expansion [FiniteDimensional ℝ Z]
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    PhysicalExpansion G H Z := by
  obtain ⟨D,hD,U,hU,σ,ρ,hσ,hreg,hρ,hE⟩ := two_shear Z G H hs ha
  obtain ⟨B,hB,hA⟩ := local_pull (rebase_left G (Z := Z) s)
    (rebase_smooth G s) (retract_continuous G s) hD
  have he : rebase G (Z := Z) s 0 = (0,center q p s a) := by
    change ((0 : Parameter d Z), point G s 0 + Bilinear.split d 0) = _
    rw [point_zero,map_zero,add_zero]
  rw [he] at hB
  refine ⟨B,hB,U,hU,σ,ρ,hσ,hreg,hρ,fun A hsub hd => ?_⟩
  obtain ⟨hc,hi,ha'⟩ := hA A hsub hd
  obtain ⟨b,hb,h0,herr⟩ := hE _ hc hi ha'
  refine ⟨b,hb,?_,fun k => ?_⟩
  · intro u hu
    rw [h0 u hu]
    simp [rebase]
  obtain ⟨C,hC,h⟩ := herr k
  refine ⟨C,hC,fun u hu I t' ht => ?_⟩
  rw [← rebase_integral G H A u I t']
  exact h u hu I t' ht

end BerryTabor.Canonical.PhaseBridge
