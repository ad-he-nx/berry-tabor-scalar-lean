module

public import BerryTabor.FrameBridgeJet
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section


/-!
# Integrated tests for the forward symbols

For a positive family the first surviving diagonal coefficient at any
action is real and nonnegative.  Consequently a single integrated upper
bound at each order on an open collar forces the zero-mode identities
there.  No uniform choice of a moving lattice site is needed.
-/

open Filter Topology MeasureTheory Set

noncomputable section
namespace BerryTabor.Polar.DiagonalTest
open IntegralActions Symbol Toroidal

/-- Extract the leading coefficient of a sampled expansion of a
nonnegative scalar. Earlier coefficients need only vanish eventually. -/
theorem leading_nonnegative {K s : ℕ} (hs : s < K) {a : ℕ → ℝ → ℂ} {b : ℕ → ℂ}
    (ht : ∀ i, Tendsto (a i) (𝓝[>] (0:ℝ)) (𝓝 (b i)))
    (ha : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i < s, a i h = 0) {C : ℝ}
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ t : ℝ, 0 ≤ t ∧
      ‖(t : ℂ) - ∑ i ∈ Finset.range K, (h:ℂ)^i * a i h‖ ≤ C * h^K) :
    0 ≤ (b s).re ∧ (b s).im = 0 := by
  classical
  let T (i : ℕ) (h : ℝ) := if s ≤ i then (h:ℂ)^(i-s) * a i h else 0
  let R (i : ℕ) := if s ≤ i then (0:ℂ)^(i-s) * b i else 0
  have ht₀ : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht₀
  have hl (i : ℕ) : Tendsto (T i) (𝓝[>] (0:ℝ)) (𝓝 (R i)) := by
    by_cases h : s ≤ i
    · simp only [T,R,h,ite_true]
      exact (ht'.pow _).mul (ht i)
    simp only [T,R,h,ite_false]
    exact tendsto_const_nhds
  have hsum : ∑ i ∈ Finset.range K, R i = b s := by
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr hs)]
    · simp [R]
    intro i _ hi
    by_cases h : s ≤ i
    · simp [R,h,zero_pow (show i-s ≠ 0 by omega)]
    simp [R,h]
  have hu := tendsto_finsetSum (Finset.range K) (fun i _ => hl i)
  rw [hsum] at hu
  have hu' : Tendsto (fun h => C * h^(K-s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (show K-s ≠ 0 by omega),mul_zero] using
      (ht₀.pow (K-s)).const_mul C
  let H (h : ℝ) (t : ℝ) := 0 ≤ t ∧
      ‖(t : ℂ) - ∑ i ∈ Finset.range K, (h:ℂ)^i * a i h‖ ≤ C * h^K
  let t (h : ℝ) : ℝ := if h₀ : ∃ t, H h t then h₀.choose else 0
  have he' : ∀ᶠ h : ℝ in 𝓝[>] 0, H h (t h) := by
    filter_upwards [he] with h hh
    change ∃ t, H h t at hh
    simp only [t,dite_eq_left hh]
    exact hh.choose_spec
  let u (h : ℝ) : ℂ := ↑(t h / h^s)
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖u h - ∑ i ∈ Finset.range K, T i h‖ ≤ C * h^(K-s) := by
    filter_upwards [he',ha,self_mem_nhdsWithin] with h hh hz (hp : 0 < h)
    have hmul : (h:ℂ)^s * (∑ i ∈ Finset.range K, T i h) =
        ∑ i ∈ Finset.range K, (h:ℂ)^i * a i h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hsi : s ≤ i
      · simp only [T,ite_eq_left hsi]
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hsi]
      simp only [T,hsi,ite_false,hz i (lt_of_not_ge hsi),mul_zero]
    have htu : (h:ℂ)^s * u h = (t h : ℂ) := by
      unfold u
      rw [Complex.ofReal_div,Complex.ofReal_pow,mul_div_cancel₀ _ (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hp.ne'))]
    apply le_of_mul_le_mul_left _ (pow_pos hp s)
    have hr := hh.2
    rw [← hmul,← htu,← mul_sub,norm_mul,norm_pow,Complex.norm_of_nonneg hp.le] at hr
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hs.le]
    exact hr
  have hv : Tendsto (fun h => u h - ∑ i ∈ Finset.range K, T i h)
      (𝓝[>] (0:ℝ)) (𝓝 0) := squeeze_zero_norm' hb hu'
  have hw : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (b s)) := by simpa using hv.add hu
  constructor
  · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hw)
    filter_upwards [he',self_mem_nhdsWithin] with h hh (hp : 0 < h)
    exact div_nonneg hh.1 (by positivity)
  · apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hw)
    exact tendsto_const_nhds

variable {d N : ℕ} {D : Set (Space d)} {θ : Offset d}
    {s : Series d} {S : Family (Operator d)}

def meanTest (D : Set (Space d)) (N : ℕ) (s : Series d) : Prop :=
  ∀ i < N, IntegrableOn (fun x => (s i () x 0).re) D ∧
    (∫ x in D, (s i () x 0).re) ≤ 0

/-- A single scalar check per order, without pointwise symbol identities. -/
theorem zero_on_open (hs : RapidModes.Represents θ N S s)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d, ∃ r : ℝ, 0 ≤ r ∧
      inner ℂ (e () n) (S h (e () n)) = r)
    (ho : IsOpen D) (hm : meanTest D N s) :
    ∀ i < N, ∀ x ∈ D, s i () x 0 = 0 := by
  obtain ⟨B,hB,hb⟩ := hs.error
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hc (j) : Continuous (fun x => s j () x 0) :=
      (((hs.nice j).good 0).smooth ()).continuous
    have hn (x) (hx : x ∈ D) : 0 ≤ (s i () x 0).re ∧ (s i () x 0).im = 0 := by
      obtain ⟨n,hn⟩ := mid_tendsto θ (0 : lattice d) () x
      apply leading_nonnegative (a := fun j h => s j () (mid θ h 0 () (n h)) 0)
        (b := fun j => s j () x 0) (C := B) hi
          (fun j => (hc j).continuousAt.tendsto.comp hn)
      · filter_upwards [hn.eventually (ho.mem_nhds hx)] with h hx j hj
        exact ih j hj (by omega) _ hx
      filter_upwards [hp,hb] with h hp hb
      obtain ⟨r,hr,he⟩ := hp (n h)
      refine ⟨r,hr,?_⟩
      rw [← he,← RapidModes.expand_entry θ h N hs.nice,add_zero,← inner_sub_right,← sub_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [e_norm,one_mul]
      exact ((S h - expand θ N s h).le_opNorm _).trans (by rw [e_norm,mul_one]; exact hb)
    let f (x : Space d) := (s i () x 0).re
    have hf : Continuous f := Complex.continuous_re.comp (hc i)
    have hnn : 0 ≤ᵐ[volume.restrict D] f :=
      (ae_restrict_mem ho.measurableSet).mono fun x hx => (hn x hx).1
    have hz : ∫ x in D, f x = 0 := le_antisymm (hm i hi).2 (integral_nonneg_of_ae hnn)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hm i hi).1).mp hz
    have hzero := Measure.eqOn_open_of_ae_eq hae ho hf.continuousOn continuousOn_const
    exact fun x hx => Complex.ext (hzero hx) (hn x hx).2

open ContinuousLinearMap (adjoint)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem schur_positive (A L : Map (State d) Y) (m : ℕ) (h : ℝ) (x : State d) :
    ∃ r : ℝ, 0 ≤ r ∧
      inner ℂ x (schurOp m (pair A A) (pair A L) (pair L L) h x) = r := by
  refine ⟨‖(FrameBridge.gap (A h) ^ m) (L h x)‖^2,sq_nonneg _,?_⟩
  have ha : adjoint (FrameBridge.gap (A h) ^ m) = FrameBridge.gap (A h) ^ m :=
    (FrameBridge.gap_self _).pow m
  rw [schurOp,Pi.sub_apply,Pi.mul_apply,Pi.star_apply,sub_apply,inner_sub_right,
    mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  erw [Complex.ofReal_pow,← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((FrameBridge.gap (A h)^m) (L h x))]
  conv_rhs =>
    rw [← ContinuousLinearMap.adjoint_inner_right,ha,← mul_apply_eq_comp,← pow_add,
      FrameBridge.gap_pow,inner_sub_right,← ContinuousLinearMap.adjoint_inner_left (A h)]
  simp only [pair,inverseProduct,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

theorem schur_zero {A L : Map (State d) Y} {g c : Series d} {m : ℕ}
    (hg : RapidModes.Represents θ N (pair A A) g)
    (hc : RapidModes.Represents θ N (pair A L) c)
    (hs : RapidModes.Represents θ N (pair L L) s)
    (ho : IsOpen D) (hm : meanTest D N (schurJet N m g c s)) :
    ∀ i < N, ∀ x ∈ D, schurJet N m g c s i () x 0 = 0 :=
  zero_on_open (schur_rep hg hc hs m)
    (.of_forall fun h n => schur_positive A L m h (e () n)) ho hm

end BerryTabor.Polar.DiagonalTest
