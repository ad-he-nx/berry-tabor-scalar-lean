module

public import BerryTabor.DivisionMoment
public import BerryTabor.DivisionLocalizationFamily

@[expose] public section


/-!
# Local classical left symbols imply the complete plane-wave formula

The equation on a coordinate patch is the ordinary Fourier integral
for the left operator applied to any test function supported there.
Its error is measured by L² and a polynomial Fourier moment.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

variable {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {N : ℕ}
    {H : X → ℝ}

def Acts (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (σ : Spatial d) (h : ℝ) (u : Amp d) (r : Lp ℂ 2 m) : Prop :=
  ∃ hi : MemLp (σ.left h u) 2 volume,
    (U.insert (u.toLp 2), U.insert (hi.toLp _) + r) ∈ (P h).graph

structure LeftFormula (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (H : X → ℝ) (ρ : Cut (E d)) (N : ℕ) (σ : Spatial d) : Prop where
  growth : HasTemperateGrowth σ.val
  principal : ∀ w : E d × E d, w.1 ∈ tsupport ρ.val →
    σ.val (0,w) = (H (U.physical w) : ℂ)
  equation : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ r : Amp d → Lp ℂ 2 m, Continuous r ∧
      ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport ρ.val →
        ‖r u‖ ≤ C*h^(N+d) * (‖u.toLp 2‖ + moment k h u) ∧ Acts U P σ h u (r u)

namespace LeftFormula
variable (L : LeftFormula U P H ρ N σ)

def complete : Complete U P H ρ N where
  B := σ.localized ρ L.growth
  leading w := by
    rw [Spatial.localized_zero]
    by_cases hw : w.1 ∈ tsupport ρ.val
    · rw [L.principal w hw]
    simp [bump,image_eq_zero_of_notMem_tsupport hw]
  symbol K hK := by
    obtain ⟨k,C,hc,he⟩ := L.equation
    obtain ⟨B,hB,hb⟩ := ρ.moment_bound k hK
    refine ⟨C * (‖ρ.schwartz.toLp 2‖ + B),by positivity,?_⟩
    filter_upwards [he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h hh (hp : 0 < h) (hl : h < 1)
    obtain ⟨r,hr,hf⟩ := hh
    refine ⟨fun ξ => r (ρ.wave (h⁻¹ • ξ)),hr.comp (ρ.wave_continuous.comp
      (show Continuous (fun ξ : E d => h⁻¹ • ξ) by fun_prop)),?_,?_⟩
    · intro ξ hξ
      have ht : h • h⁻¹ • ξ ∈ K := by rwa [smul_inv_smul₀ hp.ne']
      refine (hf _ (ρ.wave_support (h⁻¹ • ξ))).1.trans ?_
      rw [ρ.wave_norm]
      conv_rhs => rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb h hp hl.le _ ht)) (by positivity)
    · intro s _
      simp only [inv_smul_smul₀ hp.ne']
      obtain ⟨hi,hg⟩ := (hf _ (ρ.wave_support s)).2
      have hi' : hi.toLp _ = (σ.localized ρ L.growth).packet h s := by
        apply Lp.ext
        filter_upwards [hi.coeFn_toLp,((σ.localized ρ L.growth).mem h s).coeFn_toLp] with x hx hy
        rw [hx,Spatial.packet,hy,Spatial.left_wave ρ L.growth]
      rwa [ρ.wave_packet h,hi'] at hg

end LeftFormula
end BerryTabor.Canonical.Transport.Plane
