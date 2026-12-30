module

public import BerryTabor.RareRates

@[expose] public section


/-!
# Local estimates before concentration

The hypotheses concern derivatives or finite differences, projection of
continuous measure and the geometry of the retained cells. In particular
there is no probabilistic limit assumption on the point process.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BerryTabor.Rare.Scale

/-- Fixed constants on a finite collection of rectangles. -/
structure Parameters where
  a : ℝ
  β : ℝ
  m : ℝ
  κ : ℝ
  L : ℝ
  K : ℝ
  D : ℝ
  V : ℝ
  a_pos : 0 < a
  β_pos : 0 < β
  m_pos : 0 < m
  κ_pos : 0 < κ
  κ_le : κ ≤ 1
  L_nonneg : 0 ≤ L
  K_nonneg : 0 ≤ K

variable {n : ℕ} {P : Parameters}

/-- Cube data without any asymptotic conditions on h. -/
structure GridInput (M : Model) (n : ℕ) (P : Parameters) (h : ℝ) where
  grid : Lattice M.Q M.I n
  active : grid.active = M.active
  regular : grid.Regular h (width P.β h) P.m
  cubes : (Fintype.card M.Q : ℝ) * (3 * width P.β h) ^ (n + 2) ≤ P.V
  near : ∀ q, ∀ i ∈ M.active q,
    ∀ᵐ u ∂M.law q, |M.level q i u - grid.H q i| ≤ P.K * A P.a h
  variation : ∀ q, ∀ i ∈ M.active q, ∀ j ∈ M.active q, j ≠ i →
    ∀ᵐ u ∂M.law q, |(M.level q j u - grid.H q j) - (M.level q i u - grid.H q i)| ≤
      P.K * A P.a h * grid.δ q i j
  exposure : ∀ q, ∀ i ∈ M.active q, ∀ j ∈ M.active q, j ≠ i →
    Nonempty (PairExposure (M.law q) (M.level q i) (M.level q j)
      h (A P.a h) (grid.δ q i j) P.κ P.D P.L)

variable {M : ℝ → Model}

theorem eventual_grid (hg : ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (GridInput (M h) n P h)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty ((M h).AffineGrid n (depth h) h (A P.a h) (width P.β h) P.m P.K P.V P.κ P.D P.L) := by
  filter_upwards [hg, eventually_regular P.a_pos P.κ_pos P.β_pos n P.D] with h hh hs
  obtain ⟨G⟩ := hh
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hs
  exact ⟨⟨G.grid,G.active,h0,h1,h2,h3,h4,h5,G.regular,G.cubes,G.near,G.variation,G.exposure⟩⟩

/-- The remaining mean estimate is stated for the *continuous* projected
density. It may have a slower convergence rate than the lattice quadrature. -/
structure Estimates (B : Band) (ρ : ℝ → ℝ) (n : ℕ) (M : ℝ → Model) where
  params : Parameters
  K : ℝ
  C : ℝ
  D : ℝ
  V : ℝ
  F : ℝ
  S : ℝ
  T : ℝ → ℝ
  projection : Tendsto T (𝓝[>] 0) (𝓝 0)
  grid : ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (GridInput (M h) n params h)
  cells : ∀ᶠ h : ℝ in 𝓝[>] 0,
    Nonempty ((M h).CellInput B ρ (h^(n+2)) (K / A params.a h ^ 2)
      (C / A params.a h) (D * h / A params.a h ^ 2) V (F * h / width params.β h)
      (S * width params.β h^(n+1)) (T h))

theorem Estimates.smallBlocks {a b : ℝ} {hab : a < b} {r : Profile}
    (H : Estimates (Band.physical hab) r.r n M) (p : Test) :
    SmallBlocks (Band.physical hab) r p (n+2) M :=
  SmallBlocks.of_affine hab p H.params.m_pos H.params.K_nonneg H.params.L_nonneg
    H.params.κ_pos H.params.κ_le (eventual_grid H.grid) (width_limit _) (pair_limit H.params.a_pos)
    (firstEstimates H.params.a_pos H.projection H.cells)

end BerryTabor.Rare.Scale
