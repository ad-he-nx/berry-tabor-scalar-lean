module

public import BerryTabor.MatchingWaveGrowingBase

@[expose] public section


/-!
# Approximations in the relative operator norm

An operator family can have any relative coefficients whose matrix is
Hermitian after multiplying by the input weight, provided the difference
from the indicated expansion is o(h^d) in the relative norm.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {d : ℕ} {a b : ℝ} {f : Point d → ℝ} {W : Set (Point d)}

namespace GrowingLower

variable (A : GrowingLower f) (θ : Offset d)

def general (R : ℝ → Operator d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  relativeSum (basis Unit (lattice d)) (f ∘ location θ h) A.c (R h)

theorem short_bound : Remainder 1 (A.shortCoupling θ) := by
  have he := (A.coupling_bound θ).sub (A.coupling_error θ 1)
  rwa [sub_sub_cancel] at he

theorem short_control (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖A.shortCoupling θ h‖ ≤ K*h ∧ ‖(A.cut m).shortCoupling θ h‖ ≤ K*h ∧ K*h ≤ 1/4 := by
  obtain ⟨K,hK,hk⟩ := A.short_bound θ
  obtain ⟨L,hL,hl⟩ := (A.cut m).short_bound θ
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun h : ℝ => (K+L)*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using hh.const_mul (K+L)
  refine ⟨K+L,add_nonneg hK hL,?_⟩
  filter_upwards [hk,hl,self_mem_nhdsWithin,he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/4))] with h ha hb (hp : 0 < h) hs
  rw [pow_one] at ha hb
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hp.le),
    hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hp.le),hs.le⟩

/-- Relative error measured after discarding all long angular jumps. -/
def error (R : ℝ → Operator d) (h : ℝ) :=
  ‖R h - A.coupling θ h‖ + ‖A.coupling θ h - A.shortCoupling θ h‖

theorem error_bound (R : ℝ → Operator d) (h : ℝ) :
    ‖R h - A.shortCoupling θ h‖ ≤ A.error θ R h :=
  norm_sub_le_norm_sub_add_norm_sub _ (A.coupling θ h) _

variable {R : ℝ → Operator d}

theorem error_zero
    (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => A.error θ R h / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [error,add_div,Pi.sub_apply,add_zero] using
    hn.add (small_tail (A.coupling_error θ (d+1)))

theorem relative_small
    (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖R h‖ ≤ 1/2 := by
  obtain ⟨K,_,hk⟩ := A.short_control θ 0
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (A.error θ R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hu := (A.error_zero θ hn).mul (hh.pow d)
    rw [zero_mul] at hu
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    exact div_mul_cancel₀ _ (pow_pos hp d).ne'
  filter_upwards [hk,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with h ha hb
  have hl := norm_add_le (R h - A.shortCoupling θ h) (A.shortCoupling θ h)
  rw [sub_add_cancel] at hl
  linarith [A.error_bound θ R h,ha.1,ha.2.2]

theorem spectral (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (R h))
    (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      IsSelfAdjoint (A.general θ R h) ∧ Nonempty (DiscreteBasis (A.general θ R h)) := by
  filter_upwards [hs,A.relative_small θ hn,self_mem_nhdsWithin] with h hb hu (hp : 0 < h)
  exact hb.discrete (finite_location θ hf hp.ne') (fun _ => A.pos _)
    (hu.trans_lt (by norm_num))

theorem eventual_readout {P : ℝ → State d →ₗ.[ℂ] State d}
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h) ∧ Nonempty (DiscreteBasis (P h)))
    (a b : ℝ) : ∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (X h) := by
  have he (h : ℝ) : ∃ Z : Spectrum,
      IsSelfAdjoint (P h) ∧ Nonempty (DiscreteBasis (P h)) → Enumerates (P h) (Icc a b) Z := by
    by_cases hh : IsSelfAdjoint (P h) ∧ Nonempty (DiscreteBasis (P h))
    · obtain ⟨hp,⟨D⟩⟩ := hh
      exact ⟨_,fun _ => D.enumerates a b hp⟩
    exact ⟨⟨Empty,inferInstance,fun _ => 0⟩,fun hn => (hh hn).elim⟩
  choose X hx using he
  exact ⟨X,hs.mono hx⟩

end GrowingLower

def GeneralLimit (A : GrowingLower f) (W : Set (Point d)) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      GrowingStatistics V hν (A.full θ) ∧
      ∀ R : ℝ → Operator d,
        (∀ᶠ h : ℝ in 𝓝[>] 0, Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (R h)) →
        Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          GrowingStatistics V hν (A.general θ R)

end BerryTabor.Toroidal.RapidModes
