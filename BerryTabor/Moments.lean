module

public import BerryTabor.Counting
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section


/-! # From Laplace transforms to continuous functions of the Laplace coordinates -/
noncomputable section
namespace BerryTabor.Counting
open MeasureTheory Set Filter Topology

def coord (p : Test) : C(Cube,ℝ) :=
  ⟨fun v => (v p : ℝ), continuous_subtype_val.comp (continuous_apply p)⟩

def alg : Subalgebra ℝ C(Cube,ℝ) := Algebra.adjoin ℝ (range coord)

theorem separates : alg.SeparatesPoints := by
  intro x y h
  obtain ⟨p,hp⟩ := Function.ne_iff.mp h
  exact ⟨_, ⟨coord p, Algebra.subset_adjoin (mem_range_self p), rfl⟩, fun h' => hp (Subtype.ext h')⟩

def W (ν : ProbabilityMeasure Counting) (f : C(Cube,ℝ)) : ℝ :=
  ∫ m, f m.embed ∂(ν : Measure Counting)

lemma wi (ν : ProbabilityMeasure Counting) (f : C(Cube,ℝ)) :
    Integrable (fun m => f m.embed) (ν : Measure Counting) :=
  (integrable_const ‖f‖).mono' (f.continuous.comp inducing.continuous).aestronglyMeasurable
    (.of_forall fun _ => f.norm_coe_le_norm _)

lemma w_add (ν : ProbabilityMeasure Counting) (f g : C(Cube,ℝ)) :
    W ν (f + g) = W ν f + W ν g := integral_add (wi ν f) (wi ν g)

lemma w_mul (ν : ProbabilityMeasure Counting) (c : ℝ) (g : C(Cube,ℝ)) :
    W ν (algebraMap ℝ C(Cube,ℝ) c * g) = c * W ν g :=
  integral_const_mul c (fun m : Counting => g m.embed)

lemma w_dist (ν : ProbabilityMeasure Counting) (f g : C(Cube,ℝ)) {ε : ℝ}
    (h : ∀ x, ‖f x - g x‖ < ε) : dist (W ν f) (W ν g) ≤ ε := by
  rw [dist_eq_norm, W, W, ← integral_sub (wi ν f) (wi ν g)]
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono ((wi ν f).sub (wi ν g)).norm (integrable_const ε)
    fun m => (h m.embed).le).trans_eq (by simp)

def plus (p q : Test) : Test :=
  ⟨p.f + q.f, p.cont.add q.cont, fun x => add_nonneg (p.nonneg x) (q.nonneg x),
    p.compact.add q.compact⟩

lemma coord_mul (m : Counting) (p q : Test) :
    coord p m.embed * coord q m.embed = coord (plus p q) m.embed := by
  change Real.exp (-(∫ x, p.f x ∂m.μ)) * Real.exp (-(∫ x, q.f x ∂m.μ)) =
    Real.exp (-(∫ x, p.f x + q.f x ∂m.μ))
  rw [integral_add (p.cont.integrable_of_hasCompactSupport p.compact)
    (q.cont.integrable_of_hasCompactSupport q.compact), neg_add, Real.exp_add]

variable {ι : Type*} {L : Filter ι} {μ : ι → ProbabilityMeasure Counting}
    {ν : ProbabilityMeasure Counting}

def Moments (μ : ι → ProbabilityMeasure Counting) (L : Filter ι)
    (ν : ProbabilityMeasure Counting) (g : C(Cube,ℝ)) : Prop :=
  ∀ p : Test, Tendsto (fun i => W (μ i) (g * coord p)) L (𝓝 (W ν (g * coord p)))


lemma moments_of_mem (f : C(Cube,ℝ)) (hf : f ∈ alg) :
    ∀ g, Moments μ L ν g → Moments μ L ν (f * g) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨p,rfl⟩ := hf
    intro g hg q
    have he (ξ : ProbabilityMeasure Counting) :
        W ξ (coord p * g * coord q) = W ξ (g * coord (plus p q)) := by
      unfold W
      apply integral_congr_ae
      refine .of_forall fun m => ?_
      simp only [ContinuousMap.mul_apply, ← coord_mul]
      ring
    simp only [he]
    exact hg _
  | algebraMap c =>
    intro g hg q
    simp only [mul_assoc, w_mul]
    exact (hg q).const_mul c
  | add x y _ _ hx hy =>
    intro g hg q
    simp only [add_mul, w_add]
    exact (hx g hg q).add (hy g hg q)
  | mul x y _ _ hx hy =>
    intro g hg
    rw [mul_assoc]
    exact hx _ (hy _ hg)

def Converges (μ : ι → ProbabilityMeasure Counting) (L : Filter ι)
    (ν : ProbabilityMeasure Counting) : Prop :=
  ∀ p : Test, Tendsto (fun i => W (μ i) (coord p)) L (𝓝 (W ν (coord p)))

theorem Converges.cube (H : Converges μ L ν) (f : C(Cube,ℝ)) :
    Tendsto (fun i => W (μ i) f) L (𝓝 (W ν f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨⟨g,hg⟩,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    alg separates f f.continuous _ h4
  have hm : Moments μ L ν 1 := fun p => by simp only [one_mul]; exact H p
  let z : Test := ⟨0, continuous_const, fun _ => le_rfl, HasCompactSupport.zero⟩
  have he (ξ : ProbabilityMeasure Counting) : W ξ (g * 1 * coord z) = W ξ g := by
    unfold W
    apply integral_congr_ae
    refine .of_forall fun m => ?_
    have hz : coord z m.embed = 1 := by
      change Real.exp (-(∫ _ : ℝ, (0:ℝ) ∂m.μ)) = 1
      simp
    simp [hz]
  have ht := moments_of_mem g hg 1 hm z
  simp only [he] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ h4] with i hi
  have ha := w_dist (μ i) g f h
  rw [dist_comm] at ha
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    ((add_le_add (add_le_add ha hi.le) (w_dist ν g f h)).trans_lt (by linarith))

end BerryTabor.Counting
