module

public import BerryTabor.ConcentrationWeyl
public import BerryTabor.RareMoving

@[expose] public section


/-!
# Comparison with the shifted lattice in a moving energy window

No regularity of the shift or perturbation as functions of h is needed.
A bounded enlargement of the limiting band dominates the filled cells.
Membership stabilizes away from the two endpoint levels.
-/

noncomputable section

namespace BerryTabor.Weyl

open Batch Filter MeasureTheory Set Topology
open Rare.Box (Point Label site)

variable {d : ℕ} {H : Point d → ℝ} {μ r : ℝ} {ρ : ℝ → ℝ}

def tube (H : Point d → ℝ) (μ r : ℝ) := {x | |H x - μ| ≤ r}

theorem mem_tube {a b t : ℝ} {x : Point d} :
    x ∈ tube H ((a+b)/2) ((b-a)/2 + t) ↔ H x ∈ Icc (a-t) (b+t) := by
  change |H x - ((a+b)/2)| ≤ _ ↔ _
  rw [abs_le,mem_Icc]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem tube_eq (H : Point d → ℝ) (a b : ℝ) :
    tube H ((a+b)/2) ((b-a)/2) = H ⁻¹' Icc a b := by
  ext x
  simpa only [add_zero,sub_zero,mem_preimage] using
    (mem_tube (H := H) (a := a) (b := b) (t := 0) (x := x))

private theorem stable (hc : Continuous H)
    (ht : Tendsto ρ (𝓝[>] 0) (𝓝 r)) (u : ℝ → Point d)
    (hB : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (tube H μ (ρ h)))
    {x : Point d} (hx : |H x - μ| ≠ r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x ∈ Ambient.filled (tube H μ (ρ h)) h (u h) ↔ x ∈ tube H μ r := by
  let k (h : ℝ) := if hp : 0 < h then (Rare.Box.site_exists (u h) hp x).choose else 0
  have hk (h : ℝ) (hp : 0 < h) : x ∈ Rare.Box.tile (site (u h) h (k h)) h := by
    simp only [k,dite_eq_left hp]
    exact (Rare.Box.site_exists (u h) hp x).choose_spec
  have hlim : Tendsto (fun h => site (u h) h (k h)) (𝓝[>] 0) (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hε)]
      with h (hp : 0 < h) hs
    exact (Ambient.near hp (hk h hp)).trans_lt hs

  have he := ((hc.continuousAt.tendsto.comp hlim).sub (tendsto_const_nhds (x := μ))).abs
  have hf : ∀ᶠ h : ℝ in 𝓝[>] 0,
      site (u h) h (k h) ∈ tube H μ (ρ h) ↔ x ∈ tube H μ r := by
    rcases hx.lt_or_gt with h | h
    · exact (he.eventually_lt ht h).mono fun _ hh => iff_of_true hh.le h.le
    exact (ht.eventually_lt he h).mono fun _ hh => iff_of_false hh.not_ge h.not_ge
  filter_upwards [hB,hf,self_mem_nhdsWithin] with h hb hi (hp : 0 < h)
  constructor
  · intro hm
    obtain ⟨i,hi',hx'⟩ := mem_iUnion₂.mp hm
    rw [Rare.Box.site_unique (u h) hp hx' (hk h hp)] at hi'
    exact hi.mp ((mem_ambient hb hp).mp hi')
  intro hm
  exact mem_iUnion₂.mpr ⟨k h,(mem_ambient hb hp).mpr (hi.mpr hm),hk h hp⟩

theorem tube_limit (hc : Continuous H) (ht : Tendsto ρ (𝓝[>] 0) (𝓝 r))
    (hne : ∀ᵐ x ∂volume, |H x - μ| ≠ r) {δ : ℝ} (hδ : 0 < δ)
    (hB : Bornology.IsBounded (tube H μ (r+δ))) (u : ℝ → Point d) :
    Tendsto (fun h => h^d * ((ambient (tube H μ (ρ h)) h (u h)).card : ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (tube H μ r))) := by
  have hm : MeasurableSet (tube H μ r) :=
    measurableSet_le (hc.sub continuous_const).abs.measurable measurable_const
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, tube H μ (ρ h) ⊆ tube H μ (r+δ) := by
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right r hδ))] with h hh
    exact fun _ hx => le_trans hx hh.le
  obtain ⟨B,hB',hV,hb⟩ := Ambient.moving_bound hB hs u
  have hw := tendsto_measure_of_ae_tendsto_indicator
    (As := fun h => Ambient.filled (tube H μ (ρ h)) h (u h)) (𝓝[>] (0:ℝ))
    hm (fun _ => Ambient.measurable _ _ _) hB' hV hb
    (hne.mono fun _ hx => stable hc ht u (hs.mono fun _ h => hB.subset h) hx)
  have hv : volume (tube H μ r) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (le_of_tendsto hw (hb.mono fun _ h => measure_mono h))
  refine ((ENNReal.tendsto_toReal hv).comp hw).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Ambient.volume_eq _ hh _

end BerryTabor.Weyl

