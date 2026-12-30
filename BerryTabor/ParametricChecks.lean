module

public import BerryTabor.ParametricSymbol

@[expose] public section


/-! # Reading off a real prescription without assuming real-valued expansions -/
noncomputable section
namespace BerryTabor.Polar.Parametric
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Rare.Box (Point Label)
open scoped ContDiff
variable {d n k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Canonical.Transport
open RapidModes (hermitian adj_hermitian)
variable {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {tube : Set (Space d) → Set X}
    (F : ProductPatch B P S O tube)

theorem adj_gram (i : ℕ) :
    Toroidal.adj (F.physical.gram.symbol i) = F.physical.gram.symbol i := by
  have ha := F.physical.gram.mixed F.input_limited F.input_limited
  obtain ⟨s,_,_,he⟩ := ha.gram
  rw [← he,coefficients,truncate]
  split
  · exact Angular.hermitian _
  funext j x k; simp [Toroidal.adj]

theorem adj_energy (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) (i : ℕ) :
    Toroidal.adj (F.physical.energy.symbol i) = F.physical.energy.symbol i := by
  have hx := Graph.sum (fun i => (F.source i).graph F.θ (hp.mono fun _ h => h.isClosed))
  have hl := F.physical.energy.mixed F.input_limited F.output_limited
  obtain ⟨s,_,_,he⟩ := hl.matrices (hx.fourier.self hp)
  rw [← he,coefficients,truncate]
  split
  · exact Angular.hermitian _
  funext j x k; simp [Toroidal.adj]

variable {r : ℕ} (g : Response O r) (p : Response O k)

theorem checks (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h))
    (hu : ∀ x ∈ F.D, F.physical.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (ht : F.principal H) (hl : F.modelSpan)
    (hg : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
      g.coeff i (jet r (fun _ => H) () y) = F.physical.gram.symbol i () y)
    (he : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
      p.coeff i (jet k (fun _ => H) () y) = F.physical.energy.symbol i () y) :
    F.physical.Checks H g.rule p.rule := by
  have ht' := F.leading ht (F.normalized_of_unit hl hu)
  have ha := F.physical.gram.mixed F.input_limited F.input_limited
  have hc := F.physical.energy.mixed F.input_limited F.output_limited
  have hm := mixed_means_of_sample ha hc (F.physical.square.mixed F.output_limited F.output_limited)
    F.opened hu (F.span_transfer hl)
  refine ⟨hu,?_,?_,hm⟩
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
      exact hu y hy
    have hpos := Nat.pos_of_ne_zero hz
    filter_upwards [hg x hx i hpos hi] with y hy
    exact (g.recovers 1 hpos hi (ha.nice i) (ha.uniform i) (adj_gram F i) hy).symm
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
      exact (F.physical.leading_of_samples ht' hy).2
    have hpos := Nat.pos_of_ne_zero hz
    filter_upwards [he x hx i hpos hi] with y hy
    exact (p.recovers H hpos hi (hc.nice i) (hc.uniform i) (adj_energy F hp i) hy).symm

end BerryTabor.Polar.Parametric
