module

public import BerryTabor.MaslovPatch

@[expose] public section


/-!
# Finite mixed projection cover of all angles over a compact action set

All pieces use the same primitive and the same lift. A compact closed
fundamental cube suffices even at its identified faces, because the
overlap theorem applies to translated pieces.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov.Geometry
open Stationary Filter Topology PhaseBridge Set IntegralActions Toroidal
open Rare.Box (Label Point)

variable {d : ℕ} {D K : Set (E d)} {q p : E d × E d → E d}
    {a : Cover D} {t : ℝ} {C : Geometry D q p} {f : C.Branch}
    {S : E d × E d → ℝ}

def Piece.source (P : Piece C S f a t) := P.patch.z '' P.patch.D

theorem Piece.center_mem (P : Piece C S f a t) : a.val ∈ P.source :=
  ⟨_,P.patch.center,P.patch.toGenerator.source.self_of_nhds⟩

theorem Piece.source_open (P : Piece C S f a t) : IsOpen P.source := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  have hp := ((P.patch.good u hu).1.2.1.derivative t).continuousAt.tendsto
  rw [(P.patch.good u hu).1.2.2.1] at hp
  filter_upwards [hp.eventually (P.patch.opened.eventually_mem hu),
    inverse_germ P.patch hu] with y hy he
  exact ⟨_,hy,he⟩

def cube (d : ℕ) := (coord d).symm '' Icc (0 : Point d) 1

theorem cube_compact (d : ℕ) : IsCompact (cube d) :=
  isCompact_Icc.image (coord d).symm.continuous

theorem cube_representative (x : E d) :
    ∃ k : Label d, x + latticeMap d k ∈ cube d := by
  let k : Label d := fun i => -⌊coord d x i⌋
  refine ⟨k,coord d (x + latticeMap d k),?_,(coord d).symm_apply_apply _⟩
  change coord d (x + (integerAction d k : E d)) ∈ _
  rw [map_add,integerAction_coord]
  constructor
  · intro i
    change 0 ≤ coord d x i + ((-⌊coord d x i⌋ : ℤ) : ℝ)
    rw [Int.cast_neg,← sub_eq_add_neg]
    exact sub_nonneg.mpr (Int.floor_le _)
  · intro i
    change coord d x i + ((-⌊coord d x i⌋ : ℤ) : ℝ) ≤ 1
    rw [Int.cast_neg,← sub_eq_add_neg,sub_le_iff_le_add,add_comm]
    exact (Int.lt_floor_add_one _).le

/-- The selected pieces depend only on the canonical geometry, the
common branch and the compact set. They work for all orders and all
permitted sampled actions. -/
theorem Compatible.finite_cover (data : C.Compatible S f) (hK : IsCompact K) (hk : K ⊆ D) :
    ∃ (I : Finset (Cover D)) (t : I → ℝ)
      (P : ∀ i : I, Piece C S f i.val (t i)),
      (∀ i, IsOpen (P i).source) ∧ ∀ x : Cover D, x.val.2 ∈ K →
        ∃ (i : I) (k : Label d), (shift k x).val ∈ (P i).source := by
  classical
  have he (x : Cover D) : ∃ t : ℝ, Nonempty (Piece C S f x t) := (data.pieces x).exists
  choose t ht using he
  let P (x : Cover D) := Classical.choice (ht x)
  have hc : cube d ×ˢ K ⊆ ⋃ x : Cover D, (P x).source :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,mem_univ _,hk hy.2⟩, (P _).center_mem⟩
  obtain ⟨I,hI⟩ := ((cube_compact d).prod hK).elim_finite_subcover (fun x => (P x).source)
    (fun x => (P x).source_open) hc
  refine ⟨I,fun i => t i.val,fun i => P i.val,fun _ => Piece.source_open _,?_⟩
  intro x hx
  obtain ⟨k,he⟩ := cube_representative x.val.1
  have hy : (shift k x).val ∈ cube d ×ˢ K :=
    ⟨he,by change x.val.2 + 0 ∈ K; rwa [add_zero]⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hI hy)
  exact ⟨⟨i,hi⟩,k,hu⟩

end BerryTabor.Canonical.Maslov.Geometry
