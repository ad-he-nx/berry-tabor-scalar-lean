module

public import BerryTabor.MatchingWaveSpectrum

@[expose] public section


/-!
# Finite rank of the compactly supported Weyl truncation

For each mode there are only finitely many output frequencies at which
its midpoint lies in the support. A finite sum of modes and orders
therefore has finite rank for every nonzero h.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Set Filter Topology Symbol
open scoped Classical

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T U : H →L[ℂ] H}

theorem FiniteRange.zero : FiniteRange (0 : H →L[ℂ] H) :=
  ⟨⊥,inferInstance,fun _ => Submodule.zero_mem _⟩

theorem FiniteRange.add (ht : FiniteRange T) (hu : FiniteRange U) :
    FiniteRange (T + U) := by
  obtain ⟨Y,hY,hy⟩ := ht
  obtain ⟨Z,hZ,hz⟩ := hu
  exact ⟨Y ⊔ Z,inferInstance,fun x =>
    Submodule.mem_sup.mpr ⟨_,hy x,_,hz x,rfl⟩⟩

theorem FiniteRange.smul (ht : FiniteRange T) (c : ℝ) : FiniteRange (c • T) := by
  obtain ⟨Y,hY,hy⟩ := ht
  refine ⟨Y,hY,fun x => ?_⟩
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact Y.smul_mem _ (hy x)

theorem FiniteRange.sum {ι : Type*} (s : Finset ι) {A : ι → H →L[ℂ] H}
    (h : ∀ i ∈ s, FiniteRange (A i)) : FiniteRange (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem FiniteRange.of_coords {ι : Type} (b : HilbertBasis ι ℂ H) (s : Set ι)
    (hs : s.Finite) (hc : ∀ x, ∀ i ∉ s, inner ℂ (b i) (T x) = 0) : FiniteRange T := by
  let t := hs.toFinset
  refine ⟨Submodule.span ℂ (range (fun i : ↥t => b i.val)),Module.Finite.span_of_finite ℂ (finite_range _),fun x => ?_⟩
  have he : T x = Matching.window b t (T x) := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply,b.repr_apply_apply,Matching.window_coeff]
    split_ifs with h
    · rfl
    exact hc x i (fun hi => h (hs.mem_toFinset.mpr hi))
  rw [he]
  exact Matching.window_mem b t _

end

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (θ : ℝ → J → E) {h : ℝ}

theorem finite_wave (hh : h ≠ 0) (k : L) {f : J → E → ℂ} (hf : Good f) :
    FiniteRange (wave θ h k f) := by
  let z := fun j => θ h j - (1/2 : ℝ) • (k:E)
  let A (j) := {m : L | Matching.site L h (z j) m ∈ tsupport (f j)}
  have ha (j) : (A j).Finite := Matching.finite_grid L h hh (z j) (hf.compact j).isBounded
  let s := ⋃ j, Prod.mk j '' A j
  have hs : s.Finite := finite_iUnion fun j => (ha j).image _
  apply FiniteRange.of_coords (basis J L) s hs
  rintro x ⟨j,m⟩ hm
  have he : mid θ h k j (m-k) = Matching.site L h (z j) m := by
    simp only [mid,Matching.site,z,Submodule.coe_sub]
    module
  have hz : f j (Matching.site L h (z j) m) = 0 := by
    by_contra hn
    exact hm (mem_iUnion.mpr ⟨j,m,subset_tsupport _ hn,rfl⟩)
  change inner ℂ (e j m) _ = 0
  rw [inner_e,wave_coeff θ h k hf.bounded,he,hz,zero_mul]

theorem finite_quant (hh : h ≠ 0) {a : Modes J E L} (ha : Nice a) :
    FiniteRange (quant θ h a) := by
  obtain ⟨s,hs⟩ := ha.finite
  rw [quant_supported θ h hs]
  exact FiniteRange.sum s fun k _ => finite_wave θ hh k (ha.good k)

theorem finite_expand (hh : h ≠ 0) (K : ℕ) {p : ℕ → Modes J E L}
    (hp : ∀ i, Nice (p i)) : FiniteRange (expand θ K p h) :=
  FiniteRange.sum (Finset.range K) fun i _ => (finite_quant θ hh (hp i)).smul _

end BerryTabor.Toroidal
