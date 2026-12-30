module

public import BerryTabor.MatchingWaveStable
public import BerryTabor.WaveWindow

@[expose] public section


/-!
# Stability for the true sublevel unfolding on an elliptic torus
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open IntegralActions (Space coord lattice)
open Rare.Box (Point)
open scoped Classical

variable {a b : ℝ} {d : ℕ} {f : Point d → ℝ} {h : ℝ} (θ : Offset d)
    {X Y : ℝ → Spectrum} {A C : ℝ → Operator d}

theorem finite_location (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (hh : h ≠ 0)
    (R : ℝ) : {i | (f ∘ location θ h) i ≤ R}.Finite := by
  let S := (coord d).symm '' closure (f ⁻¹' Iic R)
  have hc : IsCompact S := (hf R).isCompact_closure.image (coord d).symm.continuous
  have hn := Matching.finite_grid (lattice d) h hh (θ h ()) hc.isBounded
  refine (hn.image (Prod.mk ())).subset ?_
  rintro ⟨⟨⟩,k⟩ hk
  exact ⟨k,⟨location θ h ((),k),subset_closure hk,(coord d).symm_apply_apply _⟩,rfl⟩

theorem elliptic_spectral (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hh : h ≠ 0) {T : Operator d} (hs : IsSelfAdjoint T) :
    let P := perturbed (basis Unit (lattice d)) (f ∘ location θ h) T
    IsSelfAdjoint P ∧ (∃ (c : ℝ) (K : Operator d), Inverts P c K) ∧
      Nonempty (DiscreteBasis P) := by
  have ha := finite_location θ hf hh
  exact ⟨perturbed_selfAdjoint _ _ hs,compact_resolvent _ ha hs,perturbed_discrete _ ha hs⟩

theorem elliptic_readout (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hs : ∀ h, IsSelfAdjoint (A h)) (a b : ℝ) :
    ∃ X : ℝ → Spectrum, ∀ h : ℝ, h ≠ 0 →
      Enumerates (perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A h))
        (Icc a b) (X h) := by
  have hex (h : ℝ) : ∃ Z : Spectrum, h ≠ 0 →
      Enumerates (perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A h))
        (Icc a b) Z := by
    by_cases hh : h ≠ 0
    · obtain ⟨hp,_,⟨D⟩⟩ := elliptic_spectral θ hf hh (hs h)
      exact ⟨_,fun _ => D.enumerates a b hp⟩
    exact ⟨⟨Empty,inferInstance,fun _ => 0⟩,fun hn => (hh hn).elim⟩
  choose X hx using hex
  exact ⟨X,hx⟩

variable (V : PhaseWindow volume f a b) (hν : V.band.ν ≪ volume)

theorem absolute_unfolded {Z : Spectrum} (hz : ∀ i, Z.level i ∈ Icc a b) (ε : ℝ) :
    V.absoluteLaw hν Z ε = unfoldedLaw (V.band.cumulative hν).band Z ε := by
  have he : V.band.origins = (V.band.cumulative hν).band.origins := by
    apply Subtype.ext
    change uniformBand V.band.offset (V.band.offset + V.band.mass) =
      uniformBand (V.band.F V.band.a) (V.band.F V.band.b)
    rw [V.band.bottom hν,V.band.top]
  rw [V.absoluteLaw_eq hν hz,PhaseBand.law,he]
  rfl

theorem elliptic_stable (hd : 0 < d)
    (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (A h) ∧ IsSelfAdjoint (C h))
    (hn : Tendsto (fun h => ‖C h-A h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hX : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates
      (perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A h)) (Icc a b) (X h))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates
      (perturbed (basis Unit (lattice d)) (f ∘ location θ h) (C h)) (Icc a b) (Y h))
    (hx : Tendsto (fun h => V.absoluteLaw hν (X h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ R : ℝ, {i | (f ∘ location θ h) i ≤ R}.Finite :=
    eventually_mem_nhdsWithin.mono fun h hh => finite_location θ hf (show 0 < h from hh).ne'
  have hl : WeakPoisson (V.band.cumulative hν).band d X := hx.congr'
    (hX.mono fun _ he => absolute_unfolded V hν he.1 _)
  have hr := perturbed_stable (basis Unit (lattice d)) (fun h => f ∘ location θ h)
    hd ha hs hn hX hY hl
  exact hr.congr' (hY.mono fun _ he => (absolute_unfolded V hν he.1 _).symm)

theorem small_tail {T : ℝ → Operator d} (ht : Symbol.Remainder (d+1) T) :
    Tendsto (fun h => ‖T h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := ht
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun h : ℝ => M*h) (𝓝[>] 0) (𝓝 0) := by simpa using hh.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_nonneg (norm_nonneg _) (pow_nonneg hh.le _)
  filter_upwards [hm,self_mem_nhdsWithin] with h hM (hh : 0 < h)
  rw [div_le_iff₀ (pow_pos hh d),mul_assoc,mul_comm h,← pow_succ]
  exact hM

end BerryTabor.Toroidal
