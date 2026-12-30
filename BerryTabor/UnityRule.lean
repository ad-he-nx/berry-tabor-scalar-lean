module

public import BerryTabor.UnityInsert
public import BerryTabor.UnityGrid

@[expose] public section


/-!
# Compact product rules on the exact angular support

The compact subset used in the plane-wave calculus is the image of
the angular support under the local action chart. It is chosen before
the tested operator enters the construction.
-/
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
open MeasureTheory UnitAddTorus Angular
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U V : Source m d X}
variable {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {tube : Set (E d) → Set X}
    {H : X → ℝ} {K O : Set (E d)}
open Polar (forwardOrder loss)

structure Operator (A : Sources C B tube) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (H : X → ℝ) where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)
  dom : ∀ i, (A.src i).domain P
  O : ι → Set (E d)
  opened : ∀ i, IsOpen (O i)
  contains : ∀ i (x : Cover D), projectBase x ∈ C.U i → C.q i x.val ∈ O i
  complete : ∀ i (ρ : Plane.Cut (E d)), tsupport ρ.val ⊆ O i →
    Plane.Complete (A.src i) P H ρ (forwardOrder d + loss d)

theorem Operator.classicalOn {A : Sources C B tube} (L : Operator A P H) (i : ι) :
    Plane.ClassicalOn (A.src i) P H (L.O i) (forwardOrder d + loss d) :=
  fun ρ hρ => ⟨L.complete i ρ hρ⟩

namespace Panel
variable (p : Panel c S)

def physical (x : E d × E d) := (p.site.q x,p.site.p x)

def target := p.physical '' tsupport p.weight.f

theorem target_compact : IsCompact p.target := by
  apply p.weight.compact.image_of_continuousOn
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (p.support hx).1
  have hc := (p.site.G.good _ hu).1.2.1
  exact ContinuousAt.continuousWithinAt (hc.1.continuousAt.prodMk_nhds hc.2.1.continuousAt)

variable {A : Sources C B tube} (L : Operator A P H)

theorem target_inside : Prod.fst '' p.target ⊆ L.O p.site.chart.i := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hi := (p.support hx).1
  exact L.contains _ ⟨x,p.site.inside hi⟩ (p.site.chart.piece.domain hi)

abbrev placed := A.inserted p L.dom
abbrev atom := (p.placed L).atom

def grid : Grid p.target (L.O p.site.chart.i) :=
  Grid.select p.target_compact (L.opened _) (p.target_inside L)

def symbol : Plane.Complete (A.src p.site.chart.i) P H (p.grid L).ρ
    (forwardOrder d + loss d) :=
  L.complete _ (p.grid L).ρ (p.grid L).supported

def rule : ProductRule (p.atom L).U P (forwardOrder d + loss d) :=
  (p.grid L).rule (p.symbol L) L.self

theorem rule_a : (p.rule L).a = (p.grid L).input := rfl
theorem rule_b : (p.rule L).b = (p.grid L).output (p.symbol L).B := rfl
theorem implements : Plane.Implements (p.rule L) H p.target :=
  (p.grid L).implements (p.symbol L) L.self

theorem has_rule : ∃ f : ProductRule (p.atom L).U P (forwardOrder d + loss d),
    Plane.Implements f H p.target := ⟨p.rule L,p.implements L⟩

def cut : p.site.W.Column := (p.atom L).input (p.rule L)
def applied : p.site.W.Column := (p.atom L).resultColumn (p.rule L)

theorem cut_realizes : p.Realizes (p.cut L) := by
  apply p.image_realizes p.amplitude_realizes ((p.atom L).input_image (p.rule L))
  exact fun x hx => ((p.implements L).2 _ (mem_image_of_mem p.physical hx)).self_of_nhds

theorem cut_profile : p.site.Profile (p.cut L) p.angular :=
  p.profile (p.cut_realizes L)

theorem applied_graph (x : E d × E d) :
    (p.applied L).a (0,p.site.q x,p.site.proj x) =
      (H ((A.src p.site.chart.i).physical (p.physical x)) : ℂ) *
        (p.cut L).a (0,p.site.q x,p.site.proj x) := by
  have ha := ((p.atom L).input_image (p.rule L)).2 x
  have hb := ((p.atom L).output_image (p.rule L)).2 x
  rw [(p.implements L).1,mul_assoc,← ha] at hb
  exact hb

end Panel
end BerryTabor.Canonical.Unity
