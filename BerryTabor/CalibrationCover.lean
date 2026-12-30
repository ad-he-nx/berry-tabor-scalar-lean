module

public import BerryTabor.CalibrationPiece
public import BerryTabor.MaslovCover

@[expose] public section


/-! # Finite choice of local projections on a compact action collar -/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary Maslov Maslov.Geometry
open Rare.Box (Label)

variable {d : ℕ} {D K : Set (E d)} {J : Type*} {C : Configurations D J}

structure Chart (c : C.Choice) (S : C.Primitive) where
  i : J
  a : Cover D
  t : ℝ
  piece : Piece c S i a t

variable (c : C.Choice) (S : C.Primitive)

theorem chart_at (x : Cover D) : ∃ A : Chart c S, x.val ∈ A.piece.source := by
  obtain ⟨i,hi⟩ := C.covers (projectBase x)
  obtain ⟨t,⟨P⟩⟩ := (pieces c S hi).exists
  exact ⟨⟨i,x,t,P⟩,P.mem_source⟩

theorem finite_cover (hK : IsCompact K) (hk : K ⊆ D) :
    ∃ (I : Finset (Chart c S)), ∀ x : Cover D, x.val.2 ∈ K →
        ∃ (A : I) (k : Label d), (shift k x).val ∈ A.val.piece.source := by
  classical
  have hc : cube d ×ˢ K ⊆ ⋃ A : Chart c S, A.piece.source :=
    fun y hy => mem_iUnion.mpr (chart_at c S ⟨y,mem_univ _,hk hy.2⟩)
  obtain ⟨I,hI⟩ := ((cube_compact d).prod hK).elim_finite_subcover
    (fun A : Chart c S => A.piece.source) (fun A => A.piece.source_open) hc
  refine ⟨I,fun x hx => ?_⟩
  obtain ⟨k,he⟩ := cube_representative x.val.1
  have hy : (shift k x).val ∈ cube d ×ˢ K :=
    ⟨he,by change x.val.2 + 0 ∈ K; rwa [add_zero]⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hI hy)
  exact ⟨⟨i,hi⟩,k,hu⟩

end BerryTabor.Canonical.Calibration.Configurations
