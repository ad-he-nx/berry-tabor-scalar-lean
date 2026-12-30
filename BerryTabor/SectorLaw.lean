module

public import BerryTabor.SectorReadout
public import BerryTabor.OriginScale

@[expose] public section


/-! # The Poisson process with the sector unfolding F divided by the group order -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


variable {W : Set (Point d)} {P : ℝ → Point d → ℝ}

def weight (d N : ℕ) [NeZero N] : ℝ := (Fintype.card (Group d N) : ℝ)⁻¹

theorem weight_pos (d N : ℕ) [NeZero N] : 0 < weight d N := by
  rw [weight,group_card]
  exact inv_pos.mpr (Nat.cast_pos.mpr (pow_pos (NeZero.pos _) _))

theorem law_eq (H : Point d → ℝ) (hv : sublevel H a < sublevel H b)
    (X : Spectrum) (h : ℝ) :
    intervalLaw (fun x => weight d N * sublevel H x)
      (mul_lt_mul_of_pos_left hv (weight_pos d N)) X (h^d) =
      absoluteLaw H hv X ((h*N)^d) := by
  rw [interval_scale (sublevel H) hv X _ (weight_pos d N)]
  have he : h^d / weight d N = (h*N)^d := by
    rw [weight,group_card,Nat.cast_pow,div_inv_eq_mul,mul_pow]
  rw [he]
  rfl


def Limit (N : ℕ) [NeZero N] (W : Set (Point d)) (P : ℝ → Point d → ℝ) :=
  ∀ a b : ℝ, a ≤ b → IsCompact (P 0 ⁻¹' Icc a b) → 0 < volume.real (P 0 ⁻¹' Icc a b) →
    P 0 ⁻¹' Icc a b ⊆ W → volume (P 0 ⁻¹' Iio a) ≠ ⊤ →
    ∀ K : Set (Point d), Bornology.IsBounded K →
    (∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K) →
    ∃ hv : sublevel (P 0) a < sublevel (P 0) b,
      ∀ (r : Label d) (u : ℝ → Point d),
        (∃ Y, Readout N r P u a b Y) ∧
        ∀ Y, Readout N r P u a b Y →
          Tendsto (fun h => intervalLaw (fun x => weight d N * sublevel (P 0) x)
              (mul_lt_mul_of_pos_left hv (weight_pos d N)) (Y h) (h^d))
            (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem limit_of_slow (hp : FourierLimit W (slow N P)) : Limit N W P := by
  intro a b hab hc hv hw hf K hk he
  have hh : slow N P 0 = P 0 := by simp [slow]
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (P h ⁻¹' Icc a b) :=
    he.mono fun _ h => hk.subset h

  have hl := hp a b hab (hh.symm ▸ hc) (hh.symm ▸ hv) (hh.symm ▸ hw)
    (hh.symm ▸ hf) K hk (eventually_slow he)
  rw [hh] at hl
  obtain ⟨hv',hs⟩ := hl
  refine ⟨hv',fun r u => ?_⟩
  obtain ⟨_,⟨Y,hY⟩,ht⟩ := hs (adjusted N u r)
  refine ⟨⟨_,scale_read hb hY⟩,fun Z hZ => ?_⟩
  have ht' := (ht _ (read_scaled hb hZ)).comp (scale_to_zero (Nat.cast_pos.mpr (NeZero.pos N)))
  refine ht'.congr' (.of_forall fun h => ?_)
  rw [Function.comp_apply,scale_up]
  exact (law_eq (N := N) (P 0) hv' (Z h) h).symm

end BerryTabor.Sector
