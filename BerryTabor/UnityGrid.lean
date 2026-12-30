module

public import BerryTabor.PlaneRule

@[expose] public section


/-!
# Fixing all three cutoffs before the operator varies

The grid depends only on the compact set of phase points and its open
spatial neighborhood. Both symbols in the compact product are explicit
functions of this grid and the prescribed complete plane-wave symbol.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Transport MeasureTheory
open scoped ContDiff

variable {d N : ℕ} {K : Set (E d × E d)} {O : Set (E d)}
    {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : X → ℝ}

structure Grid (K : Set (E d × E d)) (O : Set (E d)) where
  ρ : Plane.Cut (E d)
  χ : Plane.Cut ℝ
  τ : Plane.Cut (E d)
  supported : tsupport ρ.val ⊆ O
  spatial : ∀ x ∈ Prod.fst '' K, ∀ᶠ y in 𝓝 x, ρ.val y = 1
  small : ∀ᶠ h in 𝓝 (0:ℝ), χ.val h = 1
  frequencies : ∀ ξ ∈ Prod.snd '' K, ∀ᶠ η in 𝓝 ξ, τ.val η = 1

namespace Grid

theorem exists_grid (hk : IsCompact K) (ho : IsOpen O) (hi : Prod.fst '' K ⊆ O) :
    Nonempty (Grid K O) := by
  obtain ⟨ρ,hρ,hρ'⟩ := Plane.cut_exists (hk.image continuous_fst) ho hi
  obtain ⟨χ,_,hχ⟩ := Plane.cut_exists (isCompact_singleton (x := (0:ℝ)))
    isOpen_univ (subset_univ _)
  obtain ⟨τ,_,hτ⟩ := Plane.cut_exists (hk.image continuous_snd) isOpen_univ (subset_univ _)
  exact ⟨⟨ρ,χ,τ,hρ,hρ',hχ _ rfl,hτ⟩⟩

def select (hk : IsCompact K) (ho : IsOpen O) (hi : Prod.fst '' K ⊆ O) : Grid K O :=
  Classical.choice (exists_grid hk ho hi)

variable (G : Grid K O)

def input : Left.Data d → ℂ := (Plane.bump G.ρ).cut G.χ G.τ
def output (B : Plane.Spatial d) : Left.Data d → ℂ := B.cut G.χ G.τ

theorem one {w : E d × E d} (hw : w ∈ K) : ∀ᶠ z in 𝓝 ((0:ℝ),w), G.input z = 1 := by
  have hr := G.spatial _ (mem_image_of_mem Prod.fst hw)
  have hs := G.frequencies _ (mem_image_of_mem Prod.snd hw)
  have h1 : ContinuousAt (fun z : Left.Data d => z.1) ((0:ℝ),w) := by fun_prop
  have h2 : ContinuousAt (fun z : Left.Data d => z.2.1) ((0:ℝ),w) := by fun_prop
  have h3 : ContinuousAt (fun z : Left.Data d => z.2.2) ((0:ℝ),w) := by fun_prop
  filter_upwards [h1.eventually G.small,h2.eventually hr,h3.eventually hs] with z hχ hρ hτ
  simp [input,Plane.Spatial.cut,Plane.bump,hχ,hρ,hτ]

variable (L : Plane.Complete U P H G.ρ N)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h))

def rule : ProductRule U P N :=
  (L.test G.χ G.τ G.small).product (hp.mono fun _ h => h.isClosed)

theorem a : (G.rule L hp).a = G.input := rfl
theorem b : (G.rule L hp).b = G.output L.B := rfl

theorem implements : Plane.Implements (G.rule L hp) H K := by
  refine ⟨fun w => ?_,fun _ hw => G.one hw⟩
  rw [G.a,G.b,input,output,Plane.Spatial.cut,Plane.Spatial.cut,L.leading]
  ring

end Grid
end BerryTabor.Canonical.Unity
