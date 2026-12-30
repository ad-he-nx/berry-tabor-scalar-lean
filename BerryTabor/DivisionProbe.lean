module

public import BerryTabor.DivisionLift
public import BerryTabor.SpanFramePackets

@[expose] public section


/-!
# A single moving input supports every compact angular correction

The cutoff on input frequencies is fixed for the action, independently
of every correction order and of the requested profile.
-/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal Stationary
open RapidModes (TestCut)
open scoped ContDiff

variable {d n : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {D : Set (Space d)} {x : Space d} {θ : Offset d}
    {k : ℝ → lattice d} {A : Polar.Map (State d) Y}

structure Probe (D : Set (Space d)) (θ : Offset d) (k : ℝ → lattice d) where
  cut : TestCut D
  ψ : Space d → ℂ
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  unit : ψ 0 = 1
  localized : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ tsupport ψ, cut.χ (PhaseShift.point θ h (k h) + v) = 1

theorem Probe.exists (ho : IsOpen D) (hx : x ∈ D)
    (ht : Tendsto (fun h => PhaseShift.point θ h (k h)) (𝓝[>] 0) (𝓝 x))
    {U : Set (Space d)} (hu : U ∈ 𝓝 0) :
    ∃ B : Probe D θ k, tsupport B.ψ ⊆ U := by
  obtain ⟨χ,hχ,hc,hs,h₁⟩ := Critical.smooth_mask (isCompact_singleton (x := x))
    (U := D) (fun u h => ho.mem_nhds (mem_singleton_iff.mp h ▸ hx))
  obtain ⟨M,hM,V,hV,he⟩ := mem_nhds_prod_iff.mp
    ((show Continuous (fun w : Space d × Space d => w.1+w.2) by fun_prop).continuousAt
      (x := (x,0)) |>.preimage_mem_nhds (show {y | χ y = 1} ∈ 𝓝 (x+0) from
        by rw [add_zero]; exact h₁ _ (mem_singleton _)))
  obtain ⟨ρ,hρ,hk,hl,h₂⟩ := Critical.smooth_mask (isCompact_singleton (x := (0:Space d)))
    (U := U ∩ V) (by intro u h; rw [mem_singleton_iff.mp h]; exact inter_mem hu hV)
  let ψ := fun y => (ρ y : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hρ
  have hp : tsupport ψ ⊆ U ∩ V := (tsupport_comp_subset Complex.ofReal_zero ρ).trans hl
  have he₀ : ψ 0 = 1 := by
    rw [show ψ 0 = (ρ 0 : ℂ) from rfl,show ρ 0 = 1 from (h₂ _ (mem_singleton _)).eq_of_nhds,
      Complex.ofReal_one]
  refine ⟨⟨⟨χ,hχ,hc,hs⟩,ψ,hψ,hk.comp_left Complex.ofReal_zero,he₀,?_⟩,hp.trans inter_subset_left⟩
  filter_upwards [ht.eventually (show ∀ᶠ y in 𝓝 x, y ∈ M from hM)] with h hh v hv
  exact he (show (_,v) ∈ M ×ˢ V from ⟨hh,(hp hv).2⟩)

namespace Charts

variable {R : Charts d n Y} {a : R.Data}

def Match (R : Charts d n Y) (a c : R.Data) (b : Polar.Factor D) : Prop :=
  ∀ i I y, (c i).onGraph I y = (a i).onGraph I y * b.f I (R.angleAt i I y)

theorem lift_probe (ha : R.Room a) (hA : R.represents a θ A)
    (ho : IsOpen D) (hx : x ∈ D)
    (ht : Tendsto (fun h => PhaseShift.point θ h (k h)) (𝓝[>] 0) (𝓝 x)) :
    ∃ B : Probe D θ k, ∀ b : Polar.Factor D, ∃ (c : R.Data) (v : ℝ → State d) (C : ℝ),
      R.Room c ∧ R.Match a c b ∧ 0 ≤ C ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ‖v h‖ ≤ C ∧ B.cut.A θ h (v h) = v h ∧
        R.packet c h (PhaseShift.point θ h (k h)) = A h (v h) := by
  obtain ⟨U,hu,h⟩ := R.lift_exists (D := D) ha
  obtain ⟨B,hB⟩ := Probe.exists ho hx ht hu
  refine ⟨B,fun b => ?_⟩
  obtain ⟨c,he,hc⟩ := h b B.ψ B.smooth B.compact hB
  obtain ⟨C,hC,hb⟩ := PhaseShift.input_bound b θ B.smooth B.compact
  refine ⟨c,fun h => PhaseShift.input b B.ψ θ h (k h),C,hc,he.trace B.unit,hC,?_⟩
  filter_upwards [B.localized,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  exact ⟨hb h _,PhaseShift.input_fixed b B.cut hh,he.packet hA hp _⟩

end Charts
end BerryTabor.Canonical.Division
