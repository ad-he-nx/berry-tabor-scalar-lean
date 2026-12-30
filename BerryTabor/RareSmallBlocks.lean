module

public import BerryTabor.LocalLaw
public import BerryTabor.RareCellLimits
public import BerryTabor.RareAffineGrid

@[expose] public section


/-!
# Small blocks from lattice and density estimates

The two estimates are independent. The first uses single-site densities on
clipped lattice cells. The second uses exposure of two scalar coefficients and
sums the pair bound on the grid over dyadic shells.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BerryTabor
open Rare

lemma Band.interval_bound {a b : ℝ} (hab : a < b) :
    IntervalBound (Band.physical hab).μ (2 * (b-a)⁻¹) := by
  intro c r hr
  refine (Band.physical_interval hab (u := c-r) (v := c+r) (by linarith)).trans_eq ?_
  ring

theorem SmallBlocks.of_affine {a b : ℝ} (hab : a < b) {r : Profile} (p : Test)
    {n : ℕ} {M : ℝ → Rare.Model} {depth : ℝ → ℕ} {amplitude width : ℝ → ℝ}
    {m K L κ V D : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hL : 0 ≤ L) (hk : 0 < κ) (hk' : κ ≤ 1)
    (H : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty ((M h).AffineGrid n (depth h) h (amplitude h) (width h) m K V κ D L))
    (hr : Tendsto width (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto (fun h => (depth h : ℝ) * (h / amplitude h)) (𝓝[>] 0) (𝓝 0))
    (P : Model.FirstEstimates (Band.physical hab) r.r (n+2) M) :
    SmallBlocks (Band.physical hab) r p (n+2) M := by
  refine ⟨?_, P.first p (fun _ => rfl), P.small p (fun _ => rfl)⟩
  obtain ⟨R,hR,ht⟩ := p.exists_radius
  have hw := testWindow_of_scale (Band.physical hab) p (ξ := 1) zero_lt_one ht
    (ae_of_all _ fun _ => by simp [Band.physical])
  have hab' : 0 < b-a := sub_pos.mpr hab
  exact Model.affine_pair_limit hm hK hL hk hk' hw (by positivity)
    (Band.interval_bound hab) (by positivity) H hr hs

end BerryTabor
