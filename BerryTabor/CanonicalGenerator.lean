module

public import BerryTabor.CanonicalCritical

@[expose] public section


/-! # Local generating functions for arbitrary smooth symplectic changes -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}

structure Generator (q p : V × V → V) (x : V × V) (t : ℝ) where
  pos : 0 < t
  z : V × V → V × V
  S : V × V → ℝ
  source : ∀ᶠ u in 𝓝 x, z (project q p t u) = u
  target : ∀ᶠ y in 𝓝 (project q p t x), GeneratedAt q p t z S y

variable {x : V × V}

/-- One fixed auxiliary dimension works also at singular configuration projections. -/
theorem generators [FiniteDimensional ℝ V]
    (h : ∀ᶠ u in 𝓝 x, CanonicalAt q p u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Generator q p x t) := by
  filter_upwards [projection h,self_mem_nhdsWithin] with t hi (ht : 0 < t)
  obtain ⟨z,hl,hr⟩ := hi
  obtain ⟨S,hS⟩ := primitive hr
  exact ⟨ht,z,S,hl,hr.and hS⟩

namespace Generator

variable (G : Generator q p x t)

theorem graph :
    ∀ᶠ u in 𝓝 x, ∀ v, fderiv ℝ (phase G.S t) (q u,project q p t u) v =
      ⟪p u,v.1⟫ + ⟪u.1,v.2.2⟫ := by
  have hc := (G.target.self_of_nhds.1.2.1.derivative t).continuousAt
  rw [G.source.self_of_nhds] at hc
  filter_upwards [G.source,hc.eventually G.target] with u hu hy
  simpa only [hu] using hy.graph G.pos.ne'

end Generator
end BerryTabor.Canonical

