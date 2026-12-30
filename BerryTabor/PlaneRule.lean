module

public import BerryTabor.PlaneComplete

@[expose] public section


/-! # The cut operator with prescribed principal symbol on a compact set -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}
variable {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {N : ℕ}
    {H : X → ℝ} {ρ : Cut (E d)}

def ClassicalOn (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (H : X → ℝ) (O : Set (E d)) (N : ℕ) : Prop :=
  ∀ ρ : Cut (E d), tsupport ρ.val ⊆ O → Nonempty (Complete U P H ρ N)

def Implements (L : ProductRule U P N) (H : X → ℝ) (K : Set (E d × E d)) : Prop :=
  (∀ w, L.b (0,w) = (H (U.physical w) : ℂ) * L.a (0,w)) ∧
  ∀ w ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),w), L.a z = 1

theorem ClassicalOn.product {O : Set (E d)} (hL : ClassicalOn U P H O N)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) (ho : IsOpen O)
    {K : Set (E d × E d)} (hk : IsCompact K) (hi : Prod.fst '' K ⊆ O) :
    ∃ L : ProductRule U P N, Implements L H K := by
  obtain ⟨ρ,hρ,hρ'⟩ := cut_exists (hk.image continuous_fst) ho hi
  obtain ⟨χ,_,hχ⟩ := cut_exists (isCompact_singleton (x := (0:ℝ))) isOpen_univ (subset_univ _)
  obtain ⟨τ,_,hτ⟩ := cut_exists (hk.image continuous_snd) isOpen_univ (subset_univ _)
  obtain ⟨L⟩ := hL ρ hρ
  have hc : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed := hp.mono (fun _ hs => hs.isClosed)
  have he := hχ 0 rfl
  refine ⟨(L.test χ τ he).product hc,?_,?_⟩
  · intro w
    change L.B.cut χ τ (0,w) = _ * (bump ρ).cut χ τ (0,w)
    rw [Spatial.cut,Spatial.cut,L.leading]
    ring
  intro w hw
  have hr := hρ' _ (mem_image_of_mem Prod.fst hw)
  have hs := hτ _ (mem_image_of_mem Prod.snd hw)
  have h1 : ContinuousAt (fun z : Left.Data d => z.1) ((0:ℝ),w) := by fun_prop
  have h2 : ContinuousAt (fun z : Left.Data d => z.2.1) ((0:ℝ),w) := by fun_prop
  have h3 : ContinuousAt (fun z : Left.Data d => z.2.2) ((0:ℝ),w) := by fun_prop
  filter_upwards [h1.eventually he,h2.eventually hr,h3.eventually hs] with z hχz hρz hτz
  change (bump ρ).cut χ τ z = 1
  simp [Spatial.cut,bump,hχz,hρz,hτz]

end BerryTabor.Canonical.Transport.Plane
