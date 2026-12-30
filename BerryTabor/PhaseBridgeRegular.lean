module

public import BerryTabor.PhaseBridgeLocal

@[expose] public section


/-!
# Phase-free prefactor for all sufficiently small shears at a point

Every intermediate shear in the selected interval has invertible
projection. The positive and negative directions thus pair exactly,
and the resulting transverse factor is the real power h^d.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def BalancedExpansion : Prop :=
  ∃ D ∈ 𝓝 ((0 : Parameter d Z),center q p s a), ∃ U ∈ 𝓝 (0 : Parameter d Z),
  ∃ ρ : Parameter d Z → ℝ,
    (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
      let x := G.z (project q p t a + u.1)
      ρ u ^ 2 * |(jac q p t x).det| = (s*t)^d * |(jac q p s x).det|) ∧
    ∀ A : Parameter d Z × (E d × E d) → ℂ, tsupport A ⊆ D → ContDiff ℝ ∞ A →
    ∃ b : ℕ → Parameter d Z → ℂ, (∀ j, ContDiff ℝ ∞ (b j)) ∧
      (∀ u ∈ U, b 0 u = ρ u • A (u,point G s u.1)) ∧
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ U, ∀ I : E d, ∀ h : ℝ, 0 < h →
        ‖physical G H (Morse.slice A u) u.1 I h /
          oscillation h (residual G u.1 I) / (h:ℂ)^d -
          ∑ j ∈ Finset.range k, (h:ℂ)^j * b j u‖ ≤ B * h^k

theorem balanced_expansion (he : PhysicalExpansion G H Z)
    (hp : RegularPath q p a s t) : BalancedExpansion G H Z := by
  obtain ⟨D,hD,U,hU,σ,ρ,_,hf,hρ,hE⟩ := he
  refine ⟨D,hD,U,hU,ρ,hρ,fun A hsub hd => ?_⟩
  obtain ⟨b,hb,h0,herr⟩ := hE A hsub hd
  refine ⟨b,hb,h0,fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := herr k
  refine ⟨C,hC,fun u hu I t' ht => ?_⟩
  rw [← hf hp t' ht]
  exact h u hu I t' ht

theorem family_regular {ε : ℝ} (F : ∀ t : Ioo (0:ℝ) ε, Generator q p a t.val)
    (s t : Ioo (0:ℝ) ε) : RegularPath q p a s t := by
  intro c hc
  let r := s.val + c * (t.val - s.val)
  have he : r = (1-c) * s.val + c * t.val := by unfold r; ring
  have hr : r ∈ Ioo (0:ℝ) ε := by
    rw [he]
    simpa only [smul_eq_mul] using (convex_Ioo (0:ℝ) ε) s.property t.property (sub_nonneg.mpr hc.2) hc.1 (sub_add_cancel _ _)
  let K := F ⟨r,hr⟩
  have hi := mixed_injective K.target.self_of_nhds.1
  rw [K.source.self_of_nhds] at hi
  exact hi

theorem local_balanced (h : ∀ᶠ u in 𝓝 a, CanonicalAt q p u) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : ∀ t : Ioo (0:ℝ) ε, Generator q p a t.val,
      (∀ t, ContDiff ℝ ∞ (F t).S ∧ action (F t) a = 0) ∧
      ∀ (t s : Ioo (0:ℝ) ε) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        [FiniteDimensional ℝ Z], BalancedExpansion (F t) (F s) Z := by
  obtain ⟨ε,hε,F,hF,hE⟩ := local_mixed h
  refine ⟨ε,hε,F,hF,?_⟩
  intro t s Z _ _ _
  exact balanced_expansion _ _ Z (hE t s Z) (family_regular F s t)

end BerryTabor.Canonical.PhaseBridge
