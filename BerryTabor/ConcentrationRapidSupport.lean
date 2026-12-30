module

public import BerryTabor.ConcentrationRapidShort
public import BerryTabor.WaveSupport

@[expose] public section


/-! # A common compact support for short angular couplings -/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Set Topology Symbol
open IntegralActions (Space coord lattice)
open Rare.Box (Point)

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] {a : Modes J E L}

theorem short_support (ha : RapidModes a) (hu : Uniform a) (j : J) :
    ∃ K : Set E, IsCompact K ∧ ∀ (θ : ℝ → J → E) (h : ℝ) (n : L),
      h • ((n:E) + θ h j) ∉ K → short θ h a (e j n) = 0 := by
  obtain ⟨A,hA,hv⟩ := hu j
  let g (p : E × E) := p.1 - p.2
  refine ⟨g '' (A ×ˢ Metric.closedBall 0 1),
    (hA.prod (isCompact_closedBall _ _)).image (continuous_fst.sub continuous_snd),?_⟩
  intro θ h n hn
  have he : HasSum (fun k : L => (wave θ h k (mode (retain h a) k)) (e j n))
      (short θ h a (e j n)) :=
    ((ha.retained h).quant_summable θ h).hasSum.mapL (ContinuousLinearMap.apply ℂ _ (e j n))
  rw [← he.tsum_eq]
  refine (tsum_congr (g := fun _ : L => (0 : F J L)) ?_).trans tsum_zero
  intro k
  rw [wave_apply θ h k ((ha.retained h).controlled.bounded k)]
  suffices hh : mode (retain h a) k j (mid θ h k j n) = 0 by rw [hh,zero_smul]
  change (if |h| * ‖k‖ ≤ 1 then a j _ k else 0) = 0
  split_ifs with hk
  · apply hv k
    intro hm
    apply hn
    refine ⟨(mid θ h k j n,(h/2) • (k:E)),⟨hm,?_⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_div,
        abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      change |h|/2 * ‖k‖ ≤ 1
      linarith
    simp [g,mid]
  rfl

theorem short_action {d : ℕ} {a : Modes Unit (Space d) (lattice d)}
    (ha : RapidModes a) (hu : Uniform a) :
    ∃ K : Set (Point d), IsCompact K ∧ ∀ θ : Offset d, ∀ h : ℝ, ∀ i : Index d,
      location θ h i ∉ K → short θ h a (basis Unit (lattice d) i) = 0 := by
  obtain ⟨A,hA,hv⟩ := ha.short_support hu ()
  refine ⟨coord d '' A,hA.image (coord d).continuous,?_⟩
  rintro θ h ⟨⟨⟩,n⟩ hn
  exact hv θ h n fun hy => hn ⟨_,hy,rfl⟩

end BerryTabor.Toroidal.RapidModes
