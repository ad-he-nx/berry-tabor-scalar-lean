module

public import BerryTabor.RarePolarRange

@[expose] public section


/-!
# A first-order principal symbol test on a canonical graph

On one relatively compact part of a graph only the leading composition
law is needed on the physical side. A graph operator of vanishing
principal symbol is divisible by h in the same class. The class can
include arbitrary smoothing families, since the division identity is
only required for sufficiently small positive h. All higher powers of
the physical-side defect are consequences of these first-order data.
-/

open Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace BerryTabor.Polar
open Symbol

variable {F Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A T : Map F Y}

def small (K : ℕ) (T : Map F Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖T h‖ ≤ C*h^K

def post (Q : Family (Operators Y)) (T : Map F Y) : Map F Y :=
  fun h => (Q h).comp (T h)

def defect (A : Map F Y) : Family (Operators Y) :=
  1 - fun h => (A h).comp (ContinuousLinearMap.adjoint (A h))

structure GraphClass (A : Map F Y) (Z : Type) where
  ops : Submodule ℂ (Map F Y)
  symbol : ops →ₗ[ℂ] Z → ℂ
  amplitude : Z → ℂ
  unit : ∀ z, ‖amplitude z‖ = 1
  bounded : ∀ T ∈ ops, small 0 T
  vanish : ∀ T : ops, symbol T = 0 →
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0, T.val h = h • R h
  left : ∀ T ∈ ops, after A (pair A T) ∈ ops
  product : ∀ (T : ops) z, symbol ⟨_,left T.val T.property⟩ z =
    amplitude z * conj (amplitude z) * symbol T z

namespace GraphClass

variable {Z : Type} (C : GraphClass A Z)

theorem one_gain (hT : T ∈ C.ops) :
    ∃ R ∈ C.ops, ∀ᶠ h : ℝ in 𝓝[>] 0, post (defect A) T h = h • R h := by
  let V : C.ops := ⟨T,hT⟩
  let U : C.ops := ⟨_,C.left T hT⟩
  have he : C.symbol (V-U) = 0 := by
    rw [map_sub]
    apply sub_eq_zero.mpr
    funext z
    have hu : C.amplitude z * conj (C.amplitude z) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,C.unit]
      simp
    have hh := C.product V z
    rw [hu,one_mul] at hh
    exact hh.symm
  obtain ⟨R,hR,hr⟩ := C.vanish _ he
  refine ⟨R,hR,?_⟩
  filter_upwards [hr] with h hh
  rw [← hh]
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem gain (hT : T ∈ C.ops) (K : ℕ) : small K (post ((defect A)^K) T) := by
  induction K generalizing T with
  | zero =>
    rw [pow_zero]
    exact C.bounded _ hT
  | succ K ih =>
    obtain ⟨R,hR,hr⟩ := C.one_gain hT
    obtain ⟨D,hD,hd⟩ := ih hR
    refine ⟨D,hD,?_⟩
    filter_upwards [hd,hr,self_mem_nhdsWithin] with h hd hr (hp : 0 < h)
    have he : post (defect A ^ (K+1)) T h = h • post (defect A ^ K) R h := by
      rw [pow_succ]
      change ((defect A ^ K) h).comp (post (defect A) T h) = _
      rw [hr,ContinuousLinearMap.comp_smul]
      rfl
    rw [he,norm_smul,Real.norm_of_nonneg hp.le,pow_succ',mul_left_comm D]
    exact mul_le_mul_of_nonneg_left hd hp.le

end GraphClass
end BerryTabor.Polar
