module

public import BerryTabor.RareWindow

@[expose] public section


/-!
# The two-site hypothesis in coordinates

For each retained pair, we use an interval estimate for the law of the
two levels and two deterministic bounds on the variation from the background.
The conclusion is convergence of the integrated pair error to zero.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BerryTabor.Rare.Model

/-- All estimates refer to the untested levels in one cube. -/
structure PairInput (M : Model) (n N : ℕ) (h A r m K J V : ℝ) where
  grid : Lattice M.Q M.I n
  active : grid.active = M.active
  h_pos : 0 < h
  r_le : r ≤ 1
  h_le_r : h ≤ r
  amplitude : h ^ (n + 1) ≤ A
  depth : Grid.radius r N < h
  regular : grid.Regular h r m
  cubes : (Fintype.card M.Q : ℝ) * (3 * r) ^ (n + 2) ≤ V
  near : ∀ q, ∀ i ∈ M.active q,
    ∀ᵐ u ∂M.law q, |M.level q i u - grid.H q i| ≤ K * A
  variation : ∀ q, ∀ i ∈ M.active q, ∀ j ∈ M.active q, j ≠ i →
    ∀ᵐ u ∂M.law q, |(M.level q j u - grid.H q j) - (M.level q i u - grid.H q i)| ≤
      K * A * grid.δ q i j
  joint : ∀ q, ∀ i ∈ M.active q, ∀ j ∈ M.active q, j ≠ i →
    JointBound (M.law q) (M.level q i) (M.level q j) A (grid.δ q i j) J

variable {B : Band} {p : Test} {n N : ℕ} {h A r m K J V T W : ℝ}

def PairInput.data {M : Model} (H : M.PairInput n N h A r m K J V)
    (hw : TestWindow B p T) (hT : 0 ≤ T) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hint : IntervalBound B.μ W) :
    PairData (M.experiment B p (h^(n+2))) B.μ n N h A r m (K + 2*T) (W * (K+T) * J * T^2) V where
  grid := H.grid
  h_pos := H.h_pos
  A_pos := (pow_pos H.h_pos _).trans_le H.amplitude
  r_pos := H.h_pos.trans_le H.h_le_r
  r_le := H.r_le
  depth := H.depth
  regular := H.regular
  volume := (H.grid.siteMass_le H.h_pos H.h_le_r H.regular).trans H.cubes
  support := by
    intro q i j _ hc
    rw [H.active]
    obtain ⟨hi,hj,_⟩ := M.collision_witness B p (pow_pos H.h_pos _) hw
      (P := fun _ => True) (ae_of_all _ fun _ => trivial) hc
    exact ⟨hi,hj⟩
  two_site := by
    intro q i hi j hj hji hc
    have hs := H.regular.separation q i hi j hj hji
    rw [H.active] at hi hj
    have he := pow_pos H.h_pos (n+2)
    have h₁ : h^(n+2) ≤ A * H.grid.δ q i j := by
      rw [pow_succ h (n+1)]
      exact mul_le_mul H.amplitude hs.1 H.h_pos.le ((pow_pos H.h_pos _).le.trans H.amplitude)
    have h₂ : h^(n+2) ≤ A :=
      h₁.trans (mul_le_of_le_one_right ((pow_pos H.h_pos _).le.trans H.amplitude) (hs.2.trans H.r_le))
    exact ⟨M.collision_gate B p he hw hT h₁ (H.variation q i hi j hj hji) hc,
      M.collision_bound B p he hw hT h₂ (H.h_pos.trans_le hs.1) hK hJ hint
        (H.near q i hi) (H.joint q i hi j hj hji)⟩

theorem pair_limit {M : ℝ → Model} {depth : ℝ → ℕ} {amplitude width : ℝ → ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hw : TestWindow B p T) (hT : 0 ≤ T) (hint : IntervalBound B.μ W) (hW : 0 ≤ W)
    (H : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty ((M h).PairInput n (depth h) h (amplitude h) (width h) m K J V))
    (hr : Tendsto width (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto (fun h => (depth h : ℝ) * (h / amplitude h)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ((M h).experiment B p (h^(n+2))).pairError B.μ)
      (𝓝[>] 0) (𝓝 0) := by
  refine PairData.pairError_tendsto
    (Y := fun h => (M h).experiment B p (h^(n+2))) (step := fun h => h)
    (n := n) (V := V) (C := K + 2*T) (D := W * (K+T) * J * T^2)
    hm (by positivity) (by positivity) ?_ hr hs
  filter_upwards [H] with h hh
  obtain ⟨t⟩ := hh
  exact ⟨t.data hw hT hK hJ hint⟩

end BerryTabor.Rare.Model
