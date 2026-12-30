module

public import BerryTabor.ReadingLinkGeometry

@[expose] public section


/-! # The configuration chart on the base suffices for all action parameters -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal
open scoped ContDiff

variable {d : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {L R : Set (E d)} {Y Z : Set X}
    {B : Cross.Partition m J d X} {θ : Offset d}

theorem Integral.base_chart {f : E d → E d} (hf : ContDiff ℝ ∞ f)
    (e : OpenPartialHomeomorph (E d) (E d)) (he : (e : E d → E d) = f)
    (hi : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y) :
    ∃ c : Fiber.Chart (Integral.physicalMap f),
      ∀ p : Integral.Slots d, ∀ x ∈ e.source, (p,x) ∈ c.domain := by
  subst f
  let T := (OpenPartialHomeomorph.refl (Integral.Slots d)).prod e
  have hc : ∀ y ∈ T.target, ContDiffAt ℝ ∞ T.symm y := by
    intro w hw
    have hu : w.2 ∈ e.target := hw.2
    exact contDiffAt_fst.prodMk ((hi _ hu).comp w contDiffAt_snd)
  refine ⟨⟨hf.comp contDiff_snd,T,rfl,T.target,T.open_target,Subset.rfl,hc⟩,?_⟩
  intro p x hx
  have hw : (p,x) ∈ T.source := ⟨mem_univ _,hx⟩
  exact ⟨T (p,x),T.map_source hw,T.left_inv hw⟩

namespace Piece
variable (U : Piece B L Y) (V : Piece B R Z) (j : J)

theorem geometry_of_base
    (e : OpenPartialHomeomorph (E d) (E d))
    (he : (e : E d → E d) = (U.move j).f)
    (hi : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y)
    (hu : U.common V j ⊆ e.source)
    {F : E d → E d} (hf : ContDiff ℝ ∞ F)
    (ha : ∀ x ∈ U.common V j, (V.move j).f x = F ((U.move j).f x))
    {S : E d × E d → ℝ} (hl : Deck.Aligned U.patch.G S) (hr : Deck.Aligned V.patch.G S)
    (hj : Integral.Joined U.patch.G V.patch.G F θ S) :
    Nonempty (U.Geometry V j θ) := by
  obtain ⟨c,hc⟩ := Integral.base_chart (U.move j).smooth e he hi
  exact ⟨⟨c,fun p x hx => hc p x (hu hx),F,hf,ha,S,hl,hr,hj⟩⟩

end Piece
end BerryTabor.Canonical.Transport
