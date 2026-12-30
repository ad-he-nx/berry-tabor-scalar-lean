module

public import BerryTabor.MatchingLocalFourierWindows
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section


/-!
# Smooth nested cutoffs on a closed configuration manifold

Normalize an ordinary subordinate smooth partition by its Euclidean length.
Each resulting test function admits a larger smooth cutoff identically
one on a neighborhood of its closed support.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open Topology Set Filter Function Manifold
open scoped ContDiff

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {J : Type} [Fintype J]

structure Nested (U : J → Set M) where
  test : J → SquareCut M
  collar : J → SquareCut M
  sum : ∀ x, ∑ i, (test i).val x ^ 2 = 1
  smooth : ∀ i, ContMDiff 𝓘(ℝ,Model d) 𝓘(ℝ) ∞ (test i).val
  supported : ∀ i, tsupport (test i).val ⊆ U i
  larger : ∀ i, ContMDiff 𝓘(ℝ,Model d) 𝓘(ℝ) ∞ (collar i).val
  inside : ∀ i, tsupport (collar i).val ⊆ U i
  one : ∀ i x, x ∈ tsupport (test i).val → (collar i).val =ᶠ[𝓝 x] 1

variable [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, Model d) ∞ M]

theorem nested_exists (U : J → Set M) (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i) :
    Nonempty (Nested (d := d) U) := by
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Model d)
    isClosed_univ U ho hc
  let g (x : M) := ∑ i, f i x ^ 2
  have hg : ContMDiff 𝓘(ℝ,Model d) 𝓘(ℝ) ∞ g := by
    refine ContMDiff.sum (f := fun i x => f i x ^ 2) fun i _ => ?_
    simp only [sq]
    exact (f i).contMDiff.mul (f i).contMDiff
  have hp (x) : 0 < g x := by
    obtain ⟨i,hi⟩ := f.exists_pos_of_mem (mem_univ x)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos hi⟩
  let χ (i : J) (x : M) := f i x / Real.sqrt (g x)
  have hs (i) : ContMDiff 𝓘(ℝ,Model d) 𝓘(ℝ) ∞ (χ i) := by
    intro x
    have hu : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.sqrt t)⁻¹) (g x) :=
      (contDiffAt_id.sqrt (hp x).ne').inv (Real.sqrt_pos.mpr (hp x)).ne'
    simp only [χ,div_eq_mul_inv]
    exact ((f i).contMDiff x).mul (hu.contMDiffAt.comp x (hg x))
  have hsquare (x) : ∑ i, χ i x ^ 2 = 1 := by
    simp only [χ,div_pow,Real.sq_sqrt (hp x).le,← Finset.sum_div]
    exact div_self (hp x).ne'
  have hu (i x) : |χ i x| ≤ 1 := by
    have := Finset.single_le_sum (f := fun j => χ j x ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [abs_one] using (sq_le_sq.mp (show χ i x ^ 2 ≤ 1^2 by
      rwa [one_pow,← hsquare x]))
  have ht (i) : tsupport (χ i) ⊆ U i := by
    refine Subset.trans (closure_mono ?_) (hf i)
    intro x hx
    by_contra he
    exact hx (show χ i x = 0 by unfold χ; rw [notMem_support.mp he,zero_div])
  choose ψ hψ hψ' hψ'' using fun i =>
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Model d) (n := ⊤)
      (ho i).isClosed_compl (isClosed_tsupport (χ i))
      (disjoint_left.mpr fun _ h h' => h (ht i h'))
  refine ⟨{ test := fun i => ⟨χ i,(hs i).continuous.measurable,hu i⟩
            collar := fun i => ⟨ψ i,(ψ i).contMDiff.continuous.measurable,fun x => by
              rw [abs_of_nonneg (hψ'' i x).1]; exact (hψ'' i x).2⟩
            sum := hsquare
            smooth := hs
            supported := ht
            larger := fun i => (ψ i).contMDiff
            inside := ?_
            one := fun i _ hx => (hψ' i).filter_mono (nhds_le_nhdsSet hx) }⟩
  intro i x hx
  by_contra he
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (show (ψ i : M → ℝ) =ᶠ[𝓝 x] 0 from (hψ i).filter_mono
      (nhds_le_nhdsSet (show x ∈ (U i)ᶜ from he))) hx

end BerryTabor.Toroidal.FourierLocal
