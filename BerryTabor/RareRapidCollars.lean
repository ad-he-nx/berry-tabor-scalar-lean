module

public import BerryTabor.FoliationAtlas
public import BerryTabor.RareRapidAtlasMaps

@[expose] public section


/-!
# Disjoint collars for closed cells in overlapping original charts

Each selected cell admits an open action collar inside its assigned
disjoint region. Cells in the same original chart have disjoint action
collars, including cells selected in two different pieces of that chart.
Every two distinct collars lift to disjoint subsets of phase space.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor

open Rare.Box (Point)
open IntegralActions (Space coord)

namespace Selection

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    (B : Selection V O f)

theorem collars (ho : ∀ i, IsOpen (O i)) (hf : ∀ i, Continuous (f i)) :
    ∃ W : Fin B.m → Set (Point (n+2)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, B.cell i ⊆ W i) ∧
      (∀ i, W i ⊆ interiorAction V O f (B.κ i)) ∧
      ∀ i j, i ≠ j → B.κ i = B.κ j → Disjoint (W i) (W j) := by
  have hh (i j : Fin B.m) : ∃ U V : Set (Point (n+2)), IsOpen U ∧ IsOpen V ∧
      B.cell i ⊆ U ∧ B.cell j ⊆ V ∧ (i ≠ j → B.κ i = B.κ j → Disjoint U V) := by
    by_cases h : i ≠ j ∧ B.κ i = B.κ j
    · obtain ⟨U,V,hu,hv,hi,hj,hd⟩ :=
        normal_separation isClosed_Icc isClosed_Icc (B.sep h.1 h.2)
      exact ⟨U,V,hu,hv,hi,hj,fun _ _ => hd⟩
    exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
      fun hij he => (h ⟨hij,he⟩).elim⟩
  choose L R hL hR h₁ h₂ hd using hh
  let W (i) := interiorAction V O f (B.κ i) ∩ ⋂ j, L i j ∩ R j i
  refine ⟨W,fun i => ?_,fun i x hx => ?_,fun _ => inter_subset_left,?_⟩
  · exact ((ho _).inter (isOpen_Ioo.preimage (hf _))).inter
      (isOpen_iInter_of_finite fun j => (hL i j).inter (hR j i))
  · exact ⟨B.sub i hx,mem_iInter.mpr fun j => ⟨h₁ i j hx,h₂ j i hx⟩⟩
  · intro i j hij he
    exact (hd i j hij he).mono
      (fun _ hx => (mem_iInter.mp hx.2 j).1) (fun _ hx => (mem_iInter.mp hx.2 i).2)

end Selection

namespace Foliation

variable {b n d : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b d)

def fullTube (j : ι) (D : Set (Space d)) := A.U j ∩ A.π j ⁻¹' (coord d '' D)

theorem tube_sub {i} {D : Set (Space d)} (hs : D ⊆ coord d ⁻¹' A.base i) :
    A.fullTube (A.J i) D ⊆ A.region i := by
  rw [A.region_eq]
  exact inter_subset_inter Subset.rfl (preimage_mono (image_subset_iff.mpr hs))

theorem same_chart_disjoint {i j : ℕ} (hj : i ≠ j) (h : A.J i = A.J j) :
    Disjoint (A.base i) (A.base j) := by
  refine disjoint_left.mpr fun x hi hk => disjoint_left.mp (A.disjoint hj)
    (A.section_region _ hi) ?_
  have he : A.sectionAt i x = A.sectionAt j x := by simp [sectionAt,h]
  rw [he]
  exact A.section_region _ hk

variable (A : Foliation μ W ι b (n+2))
    {V : PhaseBand} {f : ℕ → Point (n+2) → ℝ}
    {B : Selection V A.base f} {D : Fin B.m → Set (Point (n+2))}

theorem distinct_actions (hd : ∀ i, D i ⊆ A.base (B.κ i))
    (hs : ∀ i j, i ≠ j → B.κ i = B.κ j → Disjoint (D i) (D j))
    (i j : Fin B.m) (hij : i ≠ j) (he : A.J (B.κ i) = A.J (B.κ j)) :
    Disjoint (coord _ ⁻¹' D i) (coord _ ⁻¹' D j) := by
  by_cases hh : B.κ i = B.κ j
  · exact (hs i j hij hh).preimage _
  · exact ((A.same_chart_disjoint hh he).mono (hd i) (hd j)).preimage _

theorem distinct_tubes (hd : ∀ i, D i ⊆ A.base (B.κ i))
    (i j : Fin B.m) (he : A.J (B.κ i) ≠ A.J (B.κ j))
    (R : Set (Space (n+2))) (hr : R ⊆ coord _ ⁻¹' D i)
    (S : Set (Space (n+2))) (hs : S ⊆ coord _ ⁻¹' D j) :
    Disjoint (A.fullTube (A.J (B.κ i)) R) (A.fullTube (A.J (B.κ j)) S) := by
  exact (A.disjoint (fun h => he (congrArg A.J h))).mono
    (A.tube_sub (hr.trans (preimage_mono (hd i)))) (A.tube_sub (hs.trans (preimage_mono (hd j))))

end Foliation
end BerryTabor
