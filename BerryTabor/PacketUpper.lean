module

public import BerryTabor.PacketBound
public import BerryTabor.PacketVolume

@[expose] public section


/-! # The Weyl upper bound without smooth functional calculus -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}


structure LocalizedBand (μ : Measure X) (H : X → ℝ) (a b : ℝ)
    (d : ℕ) (S : ℝ → SpectralBand) : Prop where
  neighborhood : ∃ t : ℝ, 0 < t ∧ μ (H ⁻¹' Icc (a-t) (b+t)) ≠ ⊤
  band : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b
  frames : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
    Nonempty (Packet.Frame μ H (S h).read (h^d) ε)

theorem LocalizedBand.upper (T : LocalizedBand μ H a b d S)
    (V : PhaseWindow μ H a b) : UpperWeyl d S V.band.mass := by
  intro c hc
  rw [V.mass] at hc
  obtain ⟨r,hr,hf,hc'⟩ := V.collar T.neighborhood hc
  let v := μ.real (H ⁻¹' Icc (a-r) (b+r))
  have hv : 0 ≤ v := measureReal_nonneg
  have hc0 := hv.trans_lt hc'
  let ε := (r^2 * (c-v)/2) / c
  have hp : 0 < ε := div_pos (half_pos (mul_pos (sq_pos_of_pos hr)
    (sub_pos.mpr hc'))) hc0
  have hε : ε * c = r^2 * (c-v)/2 := div_mul_cancel₀ _ hc0.ne'
  have hu : r^2*v < (r^2-ε)*c := by
    have hh := mul_pos (sq_pos_of_pos hr) (sub_pos.mpr (show v < c from hc'))
    linarith only [hε,hh]

  have hw : 0 < r^2 - ε := pos_of_mul_pos_left
    (lt_of_le_of_lt (mul_nonneg (sq_nonneg r) hv) hu) hc0.le
  filter_upwards [T.frames ε hp,T.band] with h hh hj
  obtain ⟨F⟩ := hh
  have he (i : (S h).read.Label) : (S h).read.level i ∈ Icc a b :=
    hj ▸ ((S h).mem i.val).mp i.property
  exact lt_of_mul_lt_mul_left ((F.count V.measurable he hr hf).trans_lt hu) hw.le

end BerryTabor
