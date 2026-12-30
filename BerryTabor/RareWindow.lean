module

public import BerryTabor.RareModel
public import BerryTabor.RarePairs

@[expose] public section


/-!
# The integrated two-site estimate

The joint small-window probability is only needed for a single pair in a
single cube, with all other vectors integrated out. The perturbation of a
level is of size A, while that of a difference is of size A times distance.
We use the first fact to save a factor A in the energy integral and the
second to restrict the lattice points to a thin slice.
-/

open Filter MeasureTheory Set

noncomputable section

namespace BerryTabor.Rare

/-- A uniform upper bound for the mass of intervals of a given radius. -/
def IntervalBound (μ : Measure ℝ) (W : ℝ) : Prop :=
  ∀ c r : ℝ, 0 ≤ r → μ.real (Icc (c - r) (c + r)) ≤ W * r

lemma integral_positive_witness {U : Type*} [MeasurableSpace U] {μ : Measure U}
    {f : U → ℝ} {p : U → Prop} (hp : ∀ᵐ u ∂μ, p u) (hf : 0 < ∫ u, f u ∂μ) :
    ∃ u, p u ∧ 0 < f u := by
  by_contra hn
  refine hf.not_ge <| integral_nonpos_of_ae ?_
  filter_upwards [hp] with u hu
  exact le_of_not_gt fun h => hn ⟨u, hu, h⟩

lemma integral_le_on_support {U : Type*} [MeasurableSpace U]
    {μ : Measure U} [IsFiniteMeasure μ] {f : U → ℝ} {s : Set U}
    {b : ℝ} (hb : 0 ≤ b) (hs : MeasurableSet s) (hn : ∀ u, 0 ≤ f u)
    (hu : ∀ᵐ u ∂μ, 0 < f u → u ∈ s ∧ f u ≤ b) :
    (∫ u, f u ∂μ) ≤ μ.real s * b := by
  have hi : Integrable (s.indicator (fun _ => b)) μ := (integrable_const b).indicator hs
  rw [← smul_eq_mul, ← integral_indicator_const b hs]
  apply integral_mono_of_nonneg (ae_of_all _ hn) hi
  filter_upwards [hu] with u hu'
  by_cases hf : 0 < f u
  · rw [indicator_of_mem (hu' hf).1]
    exact (hu' hf).2
  exact (le_of_not_gt hf).trans (indicator_nonneg (fun _ _ => hb) u)

def jointWindow {U : Type*} (x y : U → ℝ) (e t : ℝ) :=
  {u | |x u - e| ≤ t ∧ |y u - e| ≤ t}

lemma jointWindow_measurable {U : Type*} [MeasurableSpace U] {x y : U → ℝ}
    (hx : Measurable x) (hy : Measurable y) (e t : ℝ) :
    MeasurableSet (jointWindow x y e t) :=
  (measurableSet_le (continuous_abs.measurable.comp (hx.sub_const e)) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp (hy.sub_const e)) measurable_const)

/-- Bound on joint probabilities at a fixed pair. The coefficient K
absorbs the density constants of the independent variations. -/
def JointBound {U : Type*} [MeasurableSpace U] (μ : Measure U) (x y : U → ℝ)
    (A δ K : ℝ) : Prop :=
  ∀ e t : ℝ, 0 ≤ t → μ.real (jointWindow x y e t) ≤ K * t^2 / (A^2 * δ)

/-- The site support condition needed to localize a physical test to a short
energy interval. A lower bound on ρ is only needed on sampled energies. -/
def TestWindow (B : Band) (p : Test) (T : ℝ) : Prop :=
  ∀ᵐ e ∂B.μ, ∀ y ε : ℝ, 0 < ε → p.factor ((y - e) * B.ρ e / ε) ≠ 1 → |y - e| ≤ T * ε

lemma testWindow_of_scale (B : Band) (p : Test) {R ξ : ℝ} (hξ : 0 < ξ)
    (hf : ∀ t, R < |t| → p.factor t = 1) (hs : ∀ᵐ e ∂B.μ, 1 ≤ ξ * B.ρ e) :
    TestWindow B p (ξ * R) := by
  filter_upwards [hs] with e he
  intro y ε hε hn
  have hi : |(y - e) * B.ρ e / ε| ≤ R := le_of_not_gt fun h => hn (hf _ h)
  have he' : 0 < B.ρ e := pos_of_mul_pos_right (zero_lt_one.trans_le he) hξ.le
  rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, abs_mul, abs_of_pos he'] at hi
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (y-e)),
    mul_le_mul_of_nonneg_left hi hξ.le]

namespace Model

variable (M : Model) (B : Band) (p : Test) {ε : ℝ}

lemma site_pos {q : M.Q} {i : M.I} {e : ℝ} {u : M.U q}
    (hs : 0 < M.site B p ε q i e u) :
    i ∈ M.active q ∧ p.factor ((M.level q i u - e) * B.ρ e / ε) ≠ 1 := by
  by_cases hi : i ∈ M.active q
  · refine ⟨hi, fun h => ?_⟩
    simp [site, hi, h] at hs
  · simp [site, hi] at hs

lemma site_pair_pos {q : M.Q} {i j : M.I} {e : ℝ} {u : M.U q}
    (hs : 0 < M.site B p ε q i e u * M.site B p ε q j e u) :
    0 < M.site B p ε q i e u ∧ 0 < M.site B p ε q j e u :=
  ⟨pos_of_mul_pos_left hs (M.site_unit B p ε q j e u).1,
   pos_of_mul_pos_right hs (M.site_unit B p ε q i e u).1⟩

/-- Simultaneous hits force both levels into the same short test window. -/
lemma collision_witness {q : M.Q} {i j : M.I} {T : ℝ}
    (hε : 0 < ε) (hw : TestWindow B p T) {P : M.U q → Prop} (hP : ∀ᵐ u ∂M.law q, P u)
    (hc : 0 < (M.experiment B p ε).collision B.μ q i j) :
    i ∈ M.active q ∧ j ∈ M.active q ∧
      ∃ e u, P u ∧ |M.level q i u - e| ≤ T * ε ∧ |M.level q j u - e| ≤ T * ε := by
  rw [M.collision_eq] at hc
  obtain ⟨e, he, he'⟩ := integral_positive_witness hw hc
  obtain ⟨u, hu, hu'⟩ := integral_positive_witness hP he'
  obtain ⟨h₁,h₂⟩ := M.site_pair_pos B p hu'
  obtain ⟨hi, hsi⟩ := M.site_pos B p h₁
  obtain ⟨hj, hsj⟩ := M.site_pos B p h₂
  exact ⟨hi, hj, e, u, hu, he _ _ hε hsi, he _ _ hε hsj⟩

/-- Necessity of a near collision of the *background* energies. -/
lemma collision_gate {q : M.Q} {i j : M.I} {T A δ K Hᵢ Hⱼ : ℝ}
    (hε : 0 < ε) (hw : TestWindow B p T) (hT : 0 ≤ T) (he : ε ≤ A * δ)
    (hdiff : ∀ᵐ u ∂M.law q,
      |(M.level q j u - Hⱼ) - (M.level q i u - Hᵢ)| ≤ K * A * δ)
    (hc : 0 < (M.experiment B p ε).collision B.μ q i j) :
    |Hⱼ - Hᵢ| ≤ (K + 2 * T) * A * δ := by
  obtain ⟨_, _, e, u, hu, hi, hj⟩ := M.collision_witness B p hε hw hdiff hc
  rw [abs_le] at hu hi hj ⊢
  constructor <;> linarith only [hu, hi, hj, mul_le_mul_of_nonneg_left he hT]

/-- A two-level density bound times the length of the interval of possible
reference energies gives the required gain of one power of A. -/
theorem collision_bound {q : M.Q} {i j : M.I} {T A δ K W J H : ℝ}
    (hε : 0 < ε) (hw : TestWindow B p T) (hT : 0 ≤ T) (he : ε ≤ A)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hint : IntervalBound B.μ W)
    (hnear : ∀ᵐ u ∂M.law q, |M.level q i u - H| ≤ K * A)
    (hjoint : JointBound (M.law q) (M.level q i) (M.level q j) A δ J) :
    (M.experiment B p ε).collision B.μ q i j ≤
      (W * (K + T) * J * T^2) * ε^2 / (A * δ) := by
  have hA := hε.trans_le he
  let f (e : ℝ) (u : M.U q) := M.site B p ε q i e u * M.site B p ε q j e u
  have hf (e : ℝ) (u : M.U q) : 0 ≤ f e u :=
    mul_nonneg (M.site_unit B p ε q i e u).1 (M.site_unit B p ε q j e u).1
  let c := J * (T * ε)^2 / (A^2 * δ)
  have hc : 0 ≤ c := by unfold c; positivity
  let s := Icc (H - (K + T) * A) (H + (K + T) * A)
  have hb : ∀ᵐ e ∂B.μ, 0 < (∫ u, f e u ∂M.law q) →
      e ∈ s ∧ (∫ u, f e u ∂M.law q) ≤ c := by
    filter_upwards [hw] with e hwin
    intro he'
    constructor
    · obtain ⟨u, hu, hp⟩ := integral_positive_witness hnear he'
      have hl := hwin _ _ hε (M.site_pos B p (M.site_pair_pos B p hp).1).2
      rw [abs_le] at hu hl
      constructor <;> linarith only [hu, hl, mul_le_mul_of_nonneg_left he hT]
    · have hmeasure := hjoint e (T * ε) (mul_nonneg hT hε.le)
      have hm := jointWindow_measurable (M.measurable q i) (M.measurable q j) e (T * ε)
      refine le_trans (integral_le_on_support zero_le_one hm (hf e) ?_) ?_
      · refine ae_of_all _ fun u hp => ?_
        obtain ⟨h₁,h₂⟩ := M.site_pair_pos B p hp
        exact ⟨⟨hwin _ _ hε (M.site_pos B p h₁).2, hwin _ _ hε (M.site_pos B p h₂).2⟩,
          (mul_le_of_le_one_right h₁.le (M.site_unit B p ε q j e u).2).trans
            (M.site_unit B p ε q i e u).2⟩
      · rw [mul_one]
        exact hmeasure
  rw [M.collision_eq]
  have hs : MeasurableSet s := measurableSet_Icc
  have hc' := integral_le_on_support hc hs (fun e => integral_nonneg (hf e)) hb
  refine hc'.trans ((mul_le_mul_of_nonneg_right (hint H ((K + T) * A) (by positivity)) hc).trans_eq ?_)
  unfold c
  field_simp

end Model

end BerryTabor.Rare
