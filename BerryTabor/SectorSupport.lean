module

public import BerryTabor.JetFourier

@[expose] public section


/-! # Multiplicities in Fourier support subspaces -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : HilbertBasis κ ℂ E) (D : Set κ) (f : κ → ℝ)

def supported : Submodule ℂ E where
  carrier := {x | ∀ k ∉ D, inner ℂ (B k) x = 0}
  zero_mem' := fun _ _ => inner_zero_right _
  add_mem' := by
    intro x y hx hy k hk
    rw [inner_add_right,hx k hk,hy k hk,zero_add]
  smul_mem' := by
    intro c x hx k hk
    rw [inner_smul_right,hx k hk,mul_zero]

theorem supported_finrank (r : ℝ) (s : Finset κ)
    (hs : ∀ k, k ∈ s ↔ k ∈ D ∧ f k = r) :
    Module.finrank ℂ ↥(eigenspace (multiplier B f) r ⊓ supported B D) = s.card := by
  suffices hh : eigenspace (multiplier B f) r ⊓ supported B D =
      Submodule.span ℂ (range fun k : ↥s => B k.val) by
    rw [hh]
    exact (finrank_span_eq_card
      (B.orthonormal.linearIndependent.comp (fun k : ↥s => k.val) Subtype.val_injective)).trans
        (Fintype.card_coe s)

  apply le_antisymm
  · rintro x ⟨⟨hx,hx'⟩,hd⟩
    have hw : x = window B s x := by
      apply coeff_ext B
      intro k
      rw [window_coeff]
      split_ifs with hk
      · rfl
      by_cases ht : k ∈ D
      · have he := multiplier_coeff B f ⟨x,hx⟩ k
        rw [hx',inner_smul_right] at he
        have hn : (r:ℂ) ≠ (f k:ℂ) :=
          fun e => hk ((hs k).mpr ⟨ht,Complex.ofReal_injective e.symm⟩)
        exact (mul_eq_mul_right_iff.mp he).resolve_left hn
      exact hd k ht
    rw [hw]
    exact window_mem B s x
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    obtain ⟨hk,he⟩ := (hs k.val).mp k.property
    refine ⟨⟨multiplier_dom B f k.val,by rw [multiplier_eigen,he]⟩,?_⟩
    intro i hi
    exact B.orthonormal.2 (show i ≠ k.val from fun e => hi (e.symm ▸ hk))

end BerryTabor.Sector
