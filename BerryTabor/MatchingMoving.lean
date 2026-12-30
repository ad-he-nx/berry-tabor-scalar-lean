module

public import BerryTabor.MatchingEnergyVolume
public import BerryTabor.RareMoving

@[expose] public section


/-!
# Moving energy windows

The energy at positive h is the corrected symbol. At h = 0 its phase
volume determines the unfolding and the origin law. Uniform boundedness
of the positive-h action windows ensures the Weyl count.
-/

noncomputable section

namespace BerryTabor.Batch.Moving

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)

variable {n d : ℕ} {a b : ℝ} {K W : Set (Point d)} {P : ℝ → Point d → ℝ}

def spectrum (P : ℝ → Point d → ℝ) (u : ℝ → Point d) (a b : ℝ) :=
  levels (fun h => P h ⁻¹' Icc a b) P u

theorem interior_ae (hf : Measurable (P 0))
    (ha : (volume.restrict (P 0 ⁻¹' Icc a b)).map (P 0) ≪ volume) :
    (P 0 ⁻¹' Ioo a b) =ᵐ[volume] (P 0 ⁻¹' Icc a b) := by
  let μ := volume.restrict (P 0 ⁻¹' Icc a b)
  have he : ∀ᵐ y ∂μ.map (P 0), y ∈ Ioo a b := by
    have hc : ∀ᵐ y ∂μ.map (P 0), y ∈ Icc a b :=
      (ae_map_iff hf.aemeasurable (p := fun y => y ∈ Icc a b) measurableSet_Icc).mpr
        (ae_restrict_mem (hf measurableSet_Icc))
    filter_upwards [hc,ha.ae_le (Ioo_ae_eq_Icc (a := a) (b := b))] with y hy hh
    exact (hh.mpr hy)
  have hp := (ae_map_iff hf.aemeasurable (p := fun y => y ∈ Ioo a b)
    measurableSet_Ioo).mp he
  filter_upwards [(ae_restrict_iff' (hf measurableSet_Icc)).mp hp] with x hx
  exact ⟨fun h => Ioo_subset_Icc_self h,hx⟩

theorem interior_stays (hf : Continuous (Function.uncurry P)) {A : Set (Point d)}
    (hi : A ⊆ P 0 ⁻¹' Ioo a b) (hc : IsCompact A) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, A ⊆ P h ⁻¹' Icc a b := by
  have he : ({0} : Set ℝ) ×ˢ A ⊆ Function.uncurry P ⁻¹' Ioo a b := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact hi hx
  obtain ⟨U,V,hU,_,hu,hv,hh⟩ := generalized_tube_lemma isCompact_singleton hc
    (isOpen_Ioo.preimage hf) he
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds (hu (mem_singleton _)))] with h hm
  exact fun x hx => Ioo_subset_Icc_self (hh (a := (h,x)) ⟨hm,hv hx⟩)

theorem spectrum_weyl [NeZero d] (hf : ContDiff ℝ ∞ (Function.uncurry P))
    (hK : Bornology.IsBounded K) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K)
    (hne : ∀ᵐ x ∂volume.restrict (P 0 ⁻¹' Icc a b), partial₀ (P 0) x ≠ 0)
    (u : ℝ → Point d) :
    Weyl d (spectrum P u a b) (volume.real (P 0 ⁻¹' Icc a b)) := by
  apply (moving_weyl_regular hf hK hs hne u).congr'
  exact .of_forall fun h => by
    change _ = h^d * (Fintype.card ↥(ambient (P h ⁻¹' Icc a b) h (u h)) : ℝ)
    rw [Fintype.card_coe]

theorem energy_poisson {P : ℝ → Point (n+2) → ℝ} {K W : Set (Point (n+2))}
    (hf : ContDiff ℝ ∞ (Function.uncurry P))
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ (P 0) x ≠ 0) (hs : OnFrames W P)
    (hab : a ≤ b) (hb : IsCompact (P 0 ⁻¹' Icc a b))
    (hp : 0 < volume.real (P 0 ⁻¹' Icc a b)) (hw : P 0 ⁻¹' Icc a b ⊆ W)
    (hK : Bornology.IsBounded K) (hD : ∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K)
    (offset : ℝ) (u : ℝ → Point (n+2)) :
    Tendsto (fun h => (energyBand (P 0) (hf.continuous.comp
      (continuous_const.prodMk continuous_id)) hab hb hp offset).law
        (spectrum P u a b h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have hf₀ : ContDiff ℝ ∞ (P 0) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hn := ae_mono (Measure.restrict_mono hw le_rfl) hne
  have hi : P 0 ⁻¹' Ioo a b ⊆ P 0 ⁻¹' Icc a b := preimage_mono Ioo_subset_Icc_self
  have he := interior_ae (P := P) hf₀.continuous.measurable (projection_ac_of_restrict hf₀ hn)
  apply transfer (P := P) (D := fun h => P h ⁻¹' Icc a b)
    hf₀ (isOpen_Ioo.preimage hf₀.continuous)
    (measure_ne_top_of_subset hi hb.measure_lt_top.ne)
    (ae_mono (Measure.restrict_mono hi le_rfl) hn) hs (hi.trans hw)
    (by rw [Measure.restrict_congr_set he]; rfl) (hD.mono (fun _ hx => hK.subset hx))
    (fun _ ha hc => interior_stays hf.continuous ha hc) u
  rw [measureReal_congr he]
  exact spectrum_weyl hf hK hD hn u

end BerryTabor.Batch.Moving
