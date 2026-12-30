module

public import BerryTabor.ConcentrationUnit
public import BerryTabor.ConcentrationSites

@[expose] public section


/-!
# Geometry of the closed cores in the unit cube

The side length is the original j⁻² minus two strips of width j⁻³.
Cores are contained in the unit cube and pairwise disjoint, including their
boundaries. On each closed core the probe has the required affine germ.
-/

open Filter MeasureTheory Topology Set

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

variable {d : ℕ} {h : ℝ}

structure Ready (h : ℝ) : Prop where
  positive : 0 < h
  scale : 4 ≤ dyadicScale h
  small : h ≤ 1 / (dyadicScale h : ℝ)^3

theorem eventually_ready : ∀ᶠ h in 𝓝[>] (0 : ℝ), Ready h := by
  filter_upwards [self_mem_nhdsWithin,dyadicScale_tendsto.eventually (eventually_ge_atTop 4),
    Probe.Sites.dyadic_small zero_lt_one 3] with h hh hj hs
  exact ⟨hh,hj,hs⟩

lemma Ready.pos (r : Ready h) : 0 < dyadicScale h := lt_of_lt_of_le (by norm_num) r.scale

lemma Ready.large (r : Ready h) : h ≤ side h := by
  apply r.small.trans
  have hj : (4 : ℝ) ≤ dyadicScale h := by exact_mod_cast r.scale
  have hp : (0 : ℝ) < dyadicScale h := by linarith
  unfold side Scale.width
  field_simp
  linarith

lemma side_le (h : ℝ) : side h ≤ Scale.width 1 h := sub_le_self _ (by positivity)

lemma Ready.width (r : Ready h) : h ≤ Scale.width 1 h := r.large.trans (side_le _)

lemma upper (hj : 0 < dyadicScale h) (q : Q d h) (k : Fin d) :
    lo q k + side h = q.val.2.right k - 1 / (dyadicScale h : ℝ)^3 := by
  have he := q.val.2.side_length ((scale q).symm ▸ hj) k
  rw [scale q] at he
  unfold lo side Scale.width
  rw [← he]
  ring

lemma interior (hj : 0 < dyadicScale h) (q : Q d h) {x : Point d}
    (hx : x ∈ core (lo q) (side h)) (k : Fin d) :
    q.val.2.left k < x k ∧ x k < q.val.2.right k := by
  have hl := hx.1 k
  have hu := hx.2 k
  rw [shift,upper hj] at hu
  unfold lo at hl
  have hp : 0 < 1 / (dyadicScale h : ℝ)^3 := by positivity
  constructor <;> linarith

lemma subset (hj : 0 < dyadicScale h) (q : Q d h) :
    core (lo q) (side h) ⊆ core 0 1 := by
  intro x hx
  constructor
  · intro k
    exact (q.val.2.left_nonneg k).trans (interior hj q hx k).1.le
  · intro k
    simpa only [shift,Pi.zero_apply,zero_add] using
      (interior hj q hx k).2.le.trans (q.val.2.right_le k)

lemma chart_core (hj : 0 < dyadicScale h) {C : Probe.Chart d (Point d)}
    (hc : ∀ x ∈ core 0 1, C.ψ =ᶠ[𝓝 x] fun _ => 1)
    (hi : ∀ x ∈ core 0 1, ∀ k, C.coord k x = x k)
    (q : Q d h) (x : Point d) (hx : x ∈ core (lo q) (side h)) :
    C.Core q.val.2 x := by
  have hu := subset hj q hx
  refine ⟨hc x hu,fun k => ?_⟩
  have hl := hx.1 k
  have hr := hx.2 k
  rw [shift,upper hj] at hr
  unfold lo at hl
  rw [hi x hu, q.val.2.rate_eq ((scale q).symm ▸ hj), scale q]
  have hp : (0 : ℝ) < (dyadicScale h : ℝ)^3 := by positivity
  constructor <;> rw [mul_comm,← div_le_iff₀ hp] <;> linarith

theorem disjoint (hj : 0 < dyadicScale h) :
    Pairwise (Function.onFun Disjoint (fun q : Q d h => core (lo q) (side h))) := by
  intro q r hne
  have ne : q.val.2 ≠ r.val.2 := fun e => hne
    (Subtype.ext (Prod.ext ((chart q).trans (chart r).symm) e))
  obtain ⟨k,hk⟩ := Probe.Cell.separated ((scale q).trans (scale r).symm) ne
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := interior hj q hx k
  have h₂ := interior hj r hy k
  rcases hk with hk|hk <;> linarith

def patch (r : Ready h) (u : Shift d) (q : Q d h) :
    Patch (I d h) (active h u q) d h (side h) where
  x := lo q
  θ := fun k => (u k : ℝ)
  label := Subtype.val
  inj := Subtype.val_injective.injOn
  inside _ hi := mem_active.mp hi
  complete z hz := ⟨⟨z,menu r.positive (subset r.pos q hz)⟩,mem_active.mpr hz,rfl⟩

def patches (r : Ready h) (u : Shift d) :
    Patches (I d h) (Q d h) (active h u) d h (Scale.width 1 h) where
  side _ := side h
  data := patch r u
  large _ := r.large
  small _ := side_le _

lemma count_mul (d : ℕ) (hj : 0 < dyadicScale h) :
    (Fintype.card (Q d h) : ℝ) * (3 * Scale.width 1 h)^d = 3^d := by
  rw [count d hj,Nat.cast_pow,pow_mul,← mul_pow]
  unfold Scale.width
  have hp : (0 : ℝ) < dyadicScale h := by positivity
  field_simp

end BerryTabor.Rare.Box.UnitGrid
