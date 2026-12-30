module

public import BerryTabor.Dense
public import BerryTabor.ProcessLaw

@[expose] public section


/-!
# Stability of the Laplace tests under matched small displacements

Sandwich the perturbed factors between the factors of two fixed nearby
tests. The comparison remains valid when arbitrarily many points occur
in a short interval, without a moment assumption.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open scoped Classical

theorem limit_of_weak {B : Band} {d : ℕ} {Y : ℝ → Spectrum} (h : WeakPoisson B d Y) :
    PoissonLimit B d Y := by
  intro p
  let f : BoundedContinuousFunction Counting ℝ := ⟨⟨fun m => m.lap p,Counting.continuous_lap p⟩,1,by
    intro m n
    change dist (m.lap p) (n.lap p) ≤ 1
    rw [Real.dist_eq]
    have hm : m.lap p ∈ Icc (0:ℝ) 1 := (m.embed p).property
    have hn : n.lap p ∈ Icc (0:ℝ) 1 := (n.embed p).property
    exact abs_le.mpr ⟨by linarith [hm.1,hn.2],by linarith [hm.2,hn.1]⟩⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  change Tendsto (fun u => Counting.W (unfoldedLaw B (Y u) (u^d)) (Counting.coord p))
    _ (𝓝 (Counting.W Poisson.unitLaw (Counting.coord p))) at ht
  simp_rw [unfoldedLaw_functional,Poisson.functional] at ht
  exact ht

/-- Two continuous, nonnegative, compactly supported approximants. -/
theorem test_bracket (p : Test) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l u : Test) (n : ℕ) (η : ℝ), 0 < η ∧ p.Supported n ∧ l.Supported n ∧
      u.Supported n ∧ |p.poisson - l.poisson| < ε ∧ |p.poisson - u.poisson| < ε ∧
      ∀ x y, |x-y| < η → u.factor x ≤ p.factor y ∧ p.factor y ≤ l.factor x := by
  obtain ⟨R,hR,hr⟩ := p.exists_radius
  have hf (x : ℝ) (hx : R < |x|) : p.f x = 0 := by
    have h := hr x hx
    simpa [Test.factor] using h
  obtain ⟨n,hn⟩ := exists_nat_gt (R+2)
  let δ := ε / (2*n+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : 2*n*δ < ε := by
    have h : δ * (2*n+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  let g (x : ℝ) := min 1 (max 0 ((n:ℝ)-|x|))
  have hg (x) : 0 ≤ g x := le_min zero_le_one (le_max_left _ _)
  have hg' (x) : g x ≤ 1 := min_le_left _ _
  have hgo (x) (hx : (n:ℝ) < |x|) : g x = 0 := by
    unfold g
    rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  let l : Test := ⟨fun x => max (p.f x - δ) 0,(p.cont.sub continuous_const).max continuous_const,
    fun _ => le_max_right _ _,p.compact.mono fun x hx => by
      simp only [Function.mem_support] at *
      contrapose! hx
      rw [hx,max_eq_right (by linarith)]⟩
  let u : Test := ⟨fun x => p.f x + δ * g x,
    p.cont.add (continuous_const.mul (show Continuous g by unfold g; fun_prop)),
    fun x => add_nonneg (p.nonneg x) (mul_nonneg hd.le (hg x)),by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(n:ℝ)) (b := n)) ?_
      intro x hx
      apply abs_le.mp
      by_contra! h
      exact hx (by simp [hf _ (by linarith : R < |x|),hgo _ h])⟩
  have hs : p.Supported n := fun x hx => hr x (by linarith)
  have hl : l.Supported n := by
    intro x hx
    simp [l,Test.factor,hf x (by linarith),max_eq_right (by linarith : -δ ≤ 0)]
  have hu : u.Supported n := by
    intro x hx
    simp [u,Test.factor,hf x (by linarith),hgo x hx]
  obtain ⟨γ,hγ,hy⟩ := Metric.uniformContinuous_iff.mp
    (p.compact.uniformContinuous_of_continuous p.cont) δ hd
  refine ⟨l,u,n,min γ 1,by positivity,hs,hl,hu,?_,?_,?_⟩
  · apply lt_of_le_of_lt (Test.poisson_dist hs hl (δ := δ) ?_) hsmall
    intro x
    refine (Rare.exp_neg_distance (p.nonneg x) (l.nonneg x)).trans ?_
    change |p.f x - max (p.f x - δ) 0| ≤ δ
    have := p.nonneg x
    rw [abs_le]
    constructor <;> grind
  · apply lt_of_le_of_lt (Test.poisson_dist hs hu (δ := δ) ?_) hsmall
    intro x
    refine (Rare.exp_neg_distance (p.nonneg x) (u.nonneg x)).trans ?_
    change |p.f x - (p.f x + δ * g x)| ≤ δ
    rw [sub_add_cancel_left,abs_neg,abs_of_nonneg (mul_nonneg hd.le (hg x))]
    exact mul_le_of_le_one_right hd.le (hg' x)
  intro x y hxy
  have hw := hy (a := x) (b := y) (by rw [Real.dist_eq]; exact (lt_min_iff.mp hxy).1)
  rw [Real.dist_eq,abs_lt] at hw
  simp only [Test.factor,Real.exp_le_exp,neg_le_neg_iff]
  constructor
  · change p.f y ≤ p.f x + δ * g x
    by_cases h : R < |y|
    · rw [hf _ h]
      exact add_nonneg (p.nonneg _) (mul_nonneg hd.le (hg _))
    have hb : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
    have h1 : g x = 1 := min_eq_left ((show 1 ≤ (n:ℝ)-|x| by
      linarith [(lt_min_iff.mp hxy).2]).trans (le_max_right _ _))
    rw [h1,mul_one]
    linarith [hw.1]
  · exact max_le (by linarith [hw.2] : p.f x - δ ≤ p.f y) (p.nonneg _)

end BerryTabor.Toroidal
