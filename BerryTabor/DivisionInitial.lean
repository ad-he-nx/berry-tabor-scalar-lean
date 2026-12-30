module

public import BerryTabor.DivisionFamily
public import BerryTabor.LocalExactColumns

@[expose] public section


/-!
# The first division of the physical energy residual

The on-leaf principal relation gives an exact first correction in the
original canonical windows. The new family has no prescribed trace.
-/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical Canonical.Transport
open scoped ContDiff

variable {d : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {tube : Set (Space d) → Set X} {x : Space d}
    (F : ProductPatch B P S O tube)

def charts : Division.Charts d F.count (Lp ℂ 2 m) where
  q i := (F.atoms i).q
  p i := (F.atoms i).p
  r i := (F.atoms i).r
  t i := (F.atoms i).t
  G i := (F.atoms i).G
  W i := (F.atoms i).W
  insert i := (F.atoms i).U.insert

theorem charts_represents (a : F.charts.Data) : F.charts.represents a F.θ
    (fourier (∑ i, ((F.atoms i).changeColumn (a i)).first F.θ)) := by
  intro h hh z
  change (∑ i, ((F.atoms i).changeColumn (a i)).first F.θ) h
    ((torusUnitary d).symm (e () z)) = _
  rw [Finset.sum_apply,sum_apply,Division.Charts.packet]
  apply Finset.sum_congr rfl
  intro i _
  change F.charts.insert i (fourier ((a i).A F.θ) h (e () z)) = _
  rw [Window.Column.A,operator,PhaseShift.synth_apply (finite_vectors _ _ _ _ _ hh)]
  rfl

theorem charts_input : F.charts.represents F.cut F.θ (fourier F.inputMap) :=
  F.charts_represents F.cut

theorem charts_model : F.charts.represents F.applied F.θ (fourier F.modelMap) :=
  F.charts_represents F.applied

theorem first_residual (hp : F.principal H) (hH : ContDiffOn ℝ ∞ H O) (hx : x ∈ F.D) :
    ∃ b : F.charts.Data, ∀ᶠ I in 𝓝 x, ∀ h : ℝ, 0 < h →
      F.charts.packet F.applied h I - H I • F.charts.packet F.cut h I =
      h • F.charts.packet b h I := by
  obtain ⟨G,hG,hg⟩ := JetSection.extend F.opened hx (hH.mono F.inside)
  let f := fun I => (G I : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hG
  have he : ∀ᶠ I in 𝓝 x, ∀ i y,
      (F.applied i).onGraph I y = f I * (F.cut i).onGraph I y := by
    filter_upwards [hg,F.opened.mem_nhds hx] with I hI hi i y
    rw [show f I = (H I : ℂ) from congrArg Complex.ofReal hI]
    exact (F.atoms i).trace_relation (F.localRule i) (hp I hi i) y
  obtain ⟨b,hb⟩ := F.charts.cancel F.cut F.applied hf he
  refine ⟨b,?_⟩
  filter_upwards [hg,hb] with I hI hb h hh
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (H I),RCLike.ofReal_eq_complex_ofReal,← hI]
  exact hb h hh

end BerryTabor.Polar.ProductPatch
