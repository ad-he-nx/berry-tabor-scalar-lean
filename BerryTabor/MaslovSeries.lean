module

public import BerryTabor.MaslovWeighted
public import BerryTabor.PhaseBridgeOverlap

@[expose] public section


/-!
# Stationary expansion in physical variables after the Maslov correction

The phase of the complex Gaussian is absent from the conclusion. In
particular no assumption on a path of regular shears is made. The kernel
can be replaced by one agreeing on the tested actions.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Stationary Filter Topology PhaseBridge
open scoped Matrix ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {s t : ℝ} {q p : E d × E d → E d} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Kernel (d : ℕ) :=
  (E d × E d → ℂ) → E d × E d → E d → ℝ → ℂ

def Series (s : ℝ) (K : Kernel d) (test : E d → ℝ → Prop) : Prop :=
  ∃ D ∈ 𝓝 ((0 : Parameter d Z),center q p s a), ∃ U ∈ 𝓝 (0 : Parameter d Z),
  ∃ ρ : Parameter d Z → ℝ,
    (∀ u ∈ U, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
      let x := G.z (project q p t a + u.1)
      ρ u ^ 2 * |(jac q p t x).det| = (s*t)^d * |(jac q p s x).det|) ∧
    ∀ A : Parameter d Z × (E d × E d) → ℂ, tsupport A ⊆ D → ContDiff ℝ ∞ A →
    ∃ b : ℕ → Parameter d Z → ℂ, (∀ j, ContDiff ℝ ∞ (b j)) ∧
      (∀ u ∈ U, b 0 u = ρ u • A (u,point G s u.1)) ∧
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ U, ∀ I : E d, ∀ h : ℝ, 0 < h →
        test (project q p t a + u.1).2 h →
        ‖K (Morse.slice A u) u.1 I h /
          oscillation h (residual G u.1 I) / (h:ℂ)^d -
          ∑ j ∈ Finset.range k, (h:ℂ)^j * b j u‖ ≤ B * h^k

theorem series [FiniteDimensional ℝ Z]
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) (F : ℝ)
    (K : Kernel d) (test : E d → ℝ → Prop)
    (heq : ∀ A u I h, 0 < h → test (project q p t a + u).2 h →
      K A u I h = (conj (unitWeight G F : ℂ) * (unitWeight H F : ℂ)) *
        physical G H A u I h) :
    Series G Z s K test := by
  obtain ⟨D,hD,U,hU,ρ,hρ,hE⟩ := corrected G H Z F hs ha
  obtain ⟨B,hB,hA⟩ := local_pull (rebase_left G (Z := Z) s)
    (rebase_smooth G s) (retract_continuous G s) hD
  have he : rebase G (Z := Z) s 0 = (0,center q p s a) := by
    change ((0 : Parameter d Z), point G s 0 + Bilinear.split d 0) = _
    rw [point_zero,map_zero,add_zero]
  rw [he] at hB
  refine ⟨B,hB,U,hU,ρ,hρ,fun A hsub hd => ?_⟩
  obtain ⟨hc,hi,ha'⟩ := hA A hsub hd
  obtain ⟨b,hb,h0,herr⟩ := hE _ hc hi ha'
  refine ⟨b,hb,?_,fun k => ?_⟩
  · intro u hu
    rw [h0 u hu]
    simp [rebase]
  obtain ⟨C,hC,h⟩ := herr k
  refine ⟨C,hC,fun u hu I t' ht ht' => ?_⟩
  rw [heq _ _ _ _ ht ht',← rebase_integral G H A u I t',mul_div_assoc]
  exact h u hu I t' ht

end BerryTabor.Canonical.Maslov
