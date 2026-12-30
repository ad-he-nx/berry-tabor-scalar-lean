module

public import BerryTabor.UnitySplit

@[expose] public section


/-! # Each term in the split has an angular density on one genuine cell. -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}

open FourierLocal Angular

theorem shrink {v : E d} :
    closure (nearBox v) ⊆ interior (cell (origin v)) := by
  let V := {x : E d | ∀ i, |x i - v i| < 1 / 3}
  let K := {x : E d | ∀ i, |x i - v i| ≤ 1 / 5}
  have hk : IsClosed K := by
    simp only [K,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hh : closure (nearBox v) ⊆ K :=
    closure_minimal (fun _ hx i => (hx i).le) hk
  have ho : IsOpen V := by
    simp only [V,ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hKV : K ⊆ V := fun x hx i => lt_of_le_of_lt (hx i) (by norm_num)
  refine hh.trans (hKV.trans (interior_maximal ?_ ho))
  intro x hx i
  have he := abs_lt.mp (hx i)
  unfold origin
  constructor <;> linarith

def Site.origin (A : Site c S) := Unity.origin A.chart.a.val.1

theorem Site.cell_origin (A : Site c S) {x : E d × E d} (hx : x ∈ A.chart.piece.source) :
    x.1 ∈ cell A.origin := interior_subset (nearBox_cell _ (A.narrow _ hx))

theorem diagonal_cell (A : Site c S) (B : AngularOutput d)
    (ht : ∀ x, B.b (diagPoint x) ≠ 0 → x ∈ A.chart.piece.source) (x : E d) :
    ∃ v : C(Angle d,ℂ), FourierLocal.Lift v (fun y => B.b ((0,x,x),y)) A.origin ∧
      ∀ t, v t = B.b ((0,x,x),rep A.origin t) := by
  have hi : Function.support (fun y => B.b ((0,x,x),y)) ⊆ nearBox A.chart.a.val.1 :=
    fun y hy => A.narrow _ (ht (y,x) hy)
  have hc : HasCompactSupport (fun y => B.b ((0,x,x),y)) :=
    Morse.compact_slice B.compact (0,x,x)
  have hs : ContDiff ℝ ∞ (fun y => B.b ((0,x,x),y)) :=
    B.smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨v,_,h,hv⟩ := periodize hs hc ((closure_mono hi).trans shrink)
  exact ⟨v,h,hv⟩

theorem down_eq {x y : E d × E d} (hx : x ∈ univ ×ˢ D) (hy : y ∈ univ ×ˢ D) :
    down y = down x ↔ ∃ k : Label d, y = x + (latticeMap d k,0) := by
  constructor
  · intro he
    obtain ⟨k,hk⟩ := projectBase_fiber (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) (Subtype.ext he)
    exact ⟨k,congrArg Subtype.val hk⟩
  rintro ⟨k,rfl⟩
  exact congrArg Subtype.val (projectBase_shift k (⟨x,hx⟩ : Cover D))

namespace Panel
variable (A : Panel c S)

theorem weight_cell {x : E d × E d} (hx : x.1 ∈ cell A.site.origin) :
    A.weight.f x = A.weight.value (down x) := by
  by_cases hm : x.1 ∈ cell A.weight.origin
  · exact A.weight.at_cell hm
  rw [A.weight.outside_cell hm]
  by_contra hn
  have hh : sectionAt A.weight.origin (down x) ∈ tsupport A.weight.f := subset_closure (Ne.symm hn)
  have he := A.site.cell_origin (A.support hh).1
  have h := section_down A.site.origin he
  rw [down_section,section_down A.site.origin hx] at h
  exact hm (by rw [h]; exact interior_subset (A.weight.inside _ hh))

theorem weight_shift {x : E d × E d} {k : Label d}
    (hk : x + (latticeMap d k,0) ∈ A.site.chart.piece.source) :
    A.weight.f (x + (latticeMap d k,0)) = A.weight.value (down x) := by
  have hr := A.site.inside hk
  have hl : x ∈ univ ×ˢ D := ⟨mem_univ _,by simpa using hr.2⟩
  rw [A.weight_cell (A.site.cell_origin hk),(down_eq hl hr).mpr ⟨_,rfl⟩]

theorem active {x : E d × E d} (hx : x ∈ univ ×ˢ D) (hi : A.weight.value (down x) ≠ 0) :
    ∃ k : Label d, x + (latticeMap d k,0) ∈ A.site.chart.piece.source := by
  have hh : sectionAt A.weight.origin (down x) ∈ tsupport A.weight.f := subset_closure hi
  have hu := (A.support hh).1
  obtain ⟨k,hk⟩ := (down_eq hx (A.site.inside hu)).mp (down_section _ _)
  exact ⟨k,hk ▸ hu⟩

end Panel
end BerryTabor.Canonical.Unity
