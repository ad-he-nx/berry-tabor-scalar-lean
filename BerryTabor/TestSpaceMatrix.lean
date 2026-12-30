module

public import BerryTabor.TestSpacePair
public import BerryTabor.ParametricAngular
public import BerryTabor.LeadingSampleHigher

@[expose] public section


/-! # Distributional dependence of Weyl coefficients on a test symbol

Each physical matrix entry is linear and continuous in the compact
test symbol. Successive extraction along moving lattice sites produces
a distribution at each order, even when the constants in the asymptotic
estimates depend on the test symbol.
-/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : TopologicalSpace.Compacts E}

open MeasureTheory IntegralActions Symbol Toroidal Angular Polar
variable {d n i : ℕ} {θ : Offset d}
    {Q : 𝓓_{K}(E,F) → Family (Operator d)}
    {s : 𝓓_{K}(E,F) → Series d}

def LinearEntries (Q : 𝓓_{K}(E,F) → Family (Operator d)) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ u v : lattice d, ∃ L : Dual K F,
    ∀ b, L b = inner ℂ (e () u) (Q b h (e () v))

variable [CompleteSpace F]

theorem LinearEntries.coefficient (hQ : LinearEntries Q)
    (hs : ∀ b, RapidModes.Represents θ n (Q b) (s b)) (hi : i < n)
    (x : Space d) (k : lattice d) :
    ∃ L : Dual K F, ∀ b, L b = s b i () x k := by
  induction i using Nat.strongRecOn generalizing x with
  | ind i ih =>
    obtain ⟨z,hz⟩ := mid_tendsto θ (0 : lattice d) () x
    have H (h : ℝ) (hh : 0 < h) : ∃ L : Dual K F, ∀ b,
        L b = (inner ℂ (e () (z h + k)) (Q b h (e () (z h))) -
          subtractJet θ (s b) i z k h)/(h:ℂ)^i := by
      obtain ⟨A,hA⟩ := hQ h hh (z h+k) (z h)
      have hd (j : ℕ) (hj : j ∈ Finset.range i) : ∃ L : Dual K F,
          ∀ b, L b = s b j () (mid θ h k () (z h)) k :=
        ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hi) _
      choose! B hB using hd
      refine ⟨((h:ℂ)^i)⁻¹ • (A - ∑ j ∈ Finset.range i, (h:ℂ)^j • B j),fun b => ?_⟩
      simp only [smul_apply,sub_apply,sum_apply,
        smul_eq_mul,hA,div_eq_inv_mul]
      congr 2
      exact Finset.sum_congr rfl fun j hj => by rw [hB j hj]
    choose! L hL using H
    apply pointwise (l := 𝓝[>] (0:ℝ)) (T := L)
    intro b
    refine (higher_entry_limit (hs b) hi hz k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hL h hh b).symm

end BerryTabor.TestSpace
