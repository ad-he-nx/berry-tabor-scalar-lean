module

public import BerryTabor.ConcentrationUnitTiling
public import BerryTabor.RareFullLimit

@[expose] public section


/-!
# Coverage of the full unit cube

The clipped h-cells in one core cover its translate of side r-h. Their
union has volume at least (1-3/j)^d. This single estimate accounts for
both cutoff strips and all lattice clipping, uniformly in the shift.
-/

open Filter MeasureTheory Topology Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

variable {n d : ℕ} {a D h : ℝ} {Z : Type} [TopologicalSpace Z]

def loss (d : ℕ) (h : ℝ) : ℝ := 1 - (1 - 3/(dyadicScale h : ℝ))^d

theorem loss_tendsto (d : ℕ) : Tendsto (loss d) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp dyadicScale_tendsto
  have hz := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop ht
  unfold loss
  simpa only [Function.comp_apply,sub_zero,one_pow,sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow d)

lemma Ready.retained (r : Ready h) (d : ℕ) :
    (1 - 3/(dyadicScale h : ℝ))^d ≤ (Fintype.card (Q d h) : ℝ)*(side h-h)^d := by
  have hj : (4 : ℝ) ≤ dyadicScale h := by exact_mod_cast r.scale
  have hp : (0 : ℝ) < dyadicScale h := by linarith
  rw [count d r.pos,Nat.cast_pow,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)))
  have hs := (le_div_iff₀ (by positivity : 0 < (dyadicScale h : ℝ)^3)).mp r.small
  unfold side Scale.width
  field_simp
  linarith

variable (G : Principal (n+2) Z) (ha : 0 < a) (z : Z)
    (r : Valid a G.D h) (u : Shift (n+2))

lemma tiling_missing : volume.real (core 0 1 \ (principalTiling G ha z r u).union) ≤ loss (n+2) h := by
  let T := principalTiling G ha z r u
  have hm (q : T.Q) : MeasurableSet (T.region q) := (T.P.data q).region_measurable
  have hf (q : T.Q) : volume (T.region q) ≠ ∞ :=
    (measure_mono (T.P.data q).region_subset).trans_lt (core_finite _ _) |>.ne
  change volume.real (core 0 1 \ T.union) ≤ _
  rw [measureReal_sdiff (tiling_subset G ha z r u) (MeasurableSet.iUnion hm)
    (core_finite _ _).ne,core_volume _ zero_le_one,one_pow,Tiling.union,
    measureReal_iUnion_fintype (tiling_disjoint G ha z r u) hm hf,loss]
  apply sub_le_sub_left
  apply (r.toReady.retained (n+2)).trans
  have hq (q : T.Q) : (side h-h)^(n+2) ≤ volume.real (T.region q) := by
    have hc := measureReal_mono (μ := volume) ((T.P.data q).interior T.positive) (hf q)
    rw [core_volume _ (sub_nonneg.mpr (T.P.large q))] at hc
    exact hc
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hq q)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  exact hh

variable {δ η : ℝ} (z₀ : Z) {φ : (Q (n+2) h → Probe.CoeffVector (n+2)) → Z}
    (hφ : Continuous φ)
    (hδ : ∀ x ∈ core 0 1, ∀ v, |G.F (φ v) x - G.F z₀ x| ≤ δ)
    (hη : ∀ x ∈ core 0 1, ∀ v, |partial₀ (G.F (φ v)) x - partial₀ (G.F z₀) x| ≤ η)
    (hl : ∀ q : Q (n+2) h, ∀ x ∈ core (lo q) (side h), ∀ v, G.F (φ v) x =
      G.F z x + Scale.A a h * (Cube.chart (n+2)).affine q.val.2 (v q) x)

/-- Use the true reference z₀ and the frozen background z. The supplied
identities are only tested on normalized unit coordinates. -/
def full :
    FullCube (principalTiling G ha z r u) G.sliceBounds (G.profile z₀) δ η (loss (n+2) h) :=
  G.fullCube (principalTiling G ha z r u) z₀ hφ hδ hη
    (fun q x hx v => (hl q x (region_core G ha z r u q hx) v).trans
      (tiling_level G ha z r u q x (v q)).symm)
    (tiling_disjoint G ha z r u) (tiling_subset G ha z r u) (tiling_missing G ha z r u)

theorem covers : (full G ha z r u z₀ hφ hδ hη hl).Covers :=
  fun q => subset r.toReady.pos q

end BerryTabor.Rare.Box.UnitGrid
