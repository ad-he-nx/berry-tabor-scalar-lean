module

public import BerryTabor.SpanFramePackets
public import BerryTabor.SpanFrameMean
public import BerryTabor.FrameBridgeForward
public import BerryTabor.MatrixAssembly

@[expose] public section


/-! # The single-column criterion applied to mixed physical matrices -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal Angular

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d : ℕ} {D : Set (Space d)} {θ : Offset d}
    {A L : Map (Angular.Physical d) Y} {p q s : Series d}

theorem mixed_means_of_sample
    (hp : Mixed (forwardOrder d) θ A A p)
    (hq : Mixed (forwardOrder d) θ A L q)
    (hs : Mixed (forwardOrder d) θ L L s)
    (ho : IsOpen D)
    (hu : ∀ x ∈ D, p 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (hf : SampleSpan (order d+d) D θ (fourier A) (fourier L)) :
    DiagonalTest.meanTest D (forwardOrder d)
      (DiagonalTest.schurJet (forwardOrder d) (order d+d) p q s) := by
  have he : modes (1 : Space d → Angle d → ℝ) = oneMode d :=
    mode_constant (fun _ => 1)
  have ht : UnitOn p D := by
    intro x hx
    rw [hu x hx,he]
  exact hf.means (hp.bound.through_bound (torusUnitary d)) hp.rep hq.rep hs.rep ht ho
    (by unfold forwardOrder; omega) (by unfold forwardOrder; omega)

theorem mixed_means_of_span
    (hp : Mixed (forwardOrder d) θ A A p)
    (hq : Mixed (forwardOrder d) θ A L q)
    (hs : Mixed (forwardOrder d) θ L L s)
    (ho : IsOpen D)
    (hu : ∀ x ∈ D, p 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (hf : PrincipalSpan D θ (fourier A) (fourier L)) :
    DiagonalTest.meanTest D (forwardOrder d)
      (DiagonalTest.schurJet (forwardOrder d) (order d+d) p q s) :=
  mixed_means_of_sample hp hq hs ho hu (hf.sample ho _)

end BerryTabor.Polar
