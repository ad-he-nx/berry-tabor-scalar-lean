module

public import BerryTabor.LeadingSample

@[expose] public section


/-!
# Higher terms by successive subtraction on a moving column

Each scalar test can use a different input path. Earlier terms are
evaluated at the true Weyl midpoint, including the half-shift. This
avoids any rate assumption on the approaching actions.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal Angular

variable {d N K i : ℕ} {θ : Offset d} {x : Space d} {n : ℝ → lattice d}
    {s t : Series d} {Q : Family (Operator d)}

def subtractJet (θ : Offset d) (s : Series d) (i : ℕ) (n : ℝ → lattice d)
    (k : lattice d) (h : ℝ) : ℂ :=
  ∑ j ∈ Finset.range i, (h:ℂ)^j * s j () (mid θ h k () (n h)) k

theorem higher_entry_limit (hs : RapidModes.Represents θ N Q s) (hi : i < N)
    (hn : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (k : lattice d) :
    Tendsto (fun h => (inner ℂ (e () (n h+k)) (Q h (e () (n h))) -
      subtractJet θ s i n k h)/(h:ℂ)^i) (𝓝[>] 0) (𝓝 (s i () x k)) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  let a (j : ℕ) (h : ℝ) := (h:ℂ)^(j-i) * s j () (mid θ h k () (n h)) k
  let b (j : ℕ) := (0:ℂ)^(j-i) * s j () x k
  have hl (j) : Tendsto (a j) (𝓝[>] 0) (𝓝 (b j)) :=
    (ht'.pow _).mul ((((hs.nice j).good k).smooth ()).continuous.continuousAt.tendsto.comp
      (mid_limit_shift hn k))
  have hb : ∑ j ∈ Finset.Ico i N, b j = s i () x k := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨le_rfl,hi⟩)]
    · simp [b]
    intro j hj hj'
    have hji := (Finset.mem_Ico.mp hj).1
    simp [b,zero_pow (show j-i ≠ 0 by omega)]
  have ha := tendsto_finsetSum (Finset.Ico i N) fun j _ => hl j
  rw [hb] at ha
  obtain ⟨C,_,hc⟩ := hs.error
  have hC : Tendsto (fun h : ℝ => C*h^(N-i)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (show N-i ≠ 0 by omega),mul_zero] using (ht.pow (N-i)).const_mul C
  have hz : Tendsto (fun h => (inner ℂ (e () (n h+k)) (Q h (e () (n h))) -
      subtractJet θ s i n k h)/(h:ℂ)^i - ∑ j ∈ Finset.Ico i N, a j h) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hC
    filter_upwards [hc,self_mem_nhdsWithin] with h hh (hp : 0 < h)
    have he : subtractJet θ s i n k h + (h:ℂ)^i * ∑ j ∈ Finset.Ico i N, a j h =
        inner ℂ (e () (n h+k)) (expand θ N s h (e () (n h))) := by
      rw [RapidModes.expand_entry θ h N hs.nice,← Finset.sum_range_add_sum_Ico _ hi.le,
        Finset.mul_sum]
      apply congrArg (subtractJet θ s i n k h + ·)
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold a
      rw [← mul_assoc,← pow_add,
        Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1]
    apply le_of_mul_le_mul_left _ (pow_pos hp i)
    rw [mul_left_comm (h^i) C,← pow_add,Nat.add_sub_of_le hi.le]
    rw [show h^i = ‖(h:ℂ)^i‖ from by rw [norm_pow,Complex.norm_of_nonneg hp.le],← norm_mul,mul_sub,
      mul_div_cancel₀ _ (pow_ne_zero i (Complex.ofReal_ne_zero.mpr hp.ne')),
      sub_sub,he,← inner_sub_right,← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [e_norm,one_mul]
    exact ((Q h - expand θ N s h).le_opNorm _).trans (by rw [e_norm,mul_one]; exact hh)
  simpa only [sub_add_cancel,zero_add] using hz.add ha

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A L : Map (State d) Y}

def HigherSample (θ : Offset d) (A L : Map (State d) Y) (t : Series d)
    (i : ℕ) (x : Space d) : Prop :=
  ∀ k : lattice d, ∃ n : ℝ → lattice d,
    Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
    Tendsto (fun h => (inner ℂ (A h (e () (n h+k))) (L h (e () (n h))) -
      subtractJet θ t i n k h)/(h:ℂ)^i) (𝓝[>] 0) (𝓝 (t i () x k))

theorem germ_of_higher_samples (hs : RapidModes.Represents θ N (pair A L) s)
    (hK : K ≤ N) (hu : ∀ᶠ y in 𝓝 x, s 0 () y = t 0 () y)
    (ha : ∀ i, 0 < i → i < K → ∀ᶠ y in 𝓝 x, HigherSample θ A L t i y) :
    ∀ i < K, ∀ᶠ y in 𝓝 x, s i () y = t i () y := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i = 0
    · exact hz.symm ▸ hu
    have hh := (eventually_all_finset (Finset.range i)).mpr fun j hj =>
      ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hi)
    filter_upwards [eventually_eventually_nhds.mpr hh,ha i (Nat.pos_of_ne_zero hz) hi]
      with y he hy
    funext k
    obtain ⟨n,hn,ht⟩ := hy k
    refine tendsto_nhds_unique (higher_entry_limit hs (hi.trans_le hK) hn k) ?_
    apply ht.congr'
    filter_upwards [(mid_limit_shift hn k).eventually he] with h hh
    have hg : subtractJet θ t i n k h = subtractJet θ s i n k h := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hh j hj]
    rw [hg,pair,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

end BerryTabor.Polar
