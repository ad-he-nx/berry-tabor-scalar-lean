module

public import BerryTabor.RarePolarRepresent
public import BerryTabor.RarePolarLeading

@[expose] public section


/-!
# Reading principal symbols from a moving physical column

All tests use one incoming character approaching the action. Its
outgoing frequency is shifted by each fixed integer vector in turn.
Neither the rate of approach nor the estimates need be uniform in the
action or in the shift.
-/
open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal Angular

variable {d N : ℕ} {θ : Offset d} {x : Space d} {n : ℝ → lattice d}
    {s : Series d} {Q : Family (Operator d)}

theorem mid_limit_shift
    (hn : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (k : lattice d) :
    Tendsto (fun h => mid θ h k () (n h)) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [mid,Submodule.coe_zero,smul_zero,add_zero,zero_div,zero_smul] using
    hn.add ((ht.div_const 2).smul (tendsto_const_nhds (x := (k : Space d))))

theorem leading_entry_limit (hs : RapidModes.Represents θ N Q s) (hN : 0 < N)
    (hn : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (k : lattice d) :
    Tendsto (fun h => inner ℂ (e () (n h+k)) (Q h (e () (n h))))
      (𝓝[>] 0) (𝓝 (s 0 () x k)) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  let a (i : ℕ) (h : ℝ) := (h:ℂ)^i * s i () (mid θ h k () (n h)) k
  let b (i : ℕ) := (0:ℂ)^i * s i () x k
  have hl (i) : Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)) :=
    (ht'.pow i).mul ((((hs.nice i).good k).smooth ()).continuous.continuousAt.tendsto.comp
      (mid_limit_shift hn k))
  have hb : ∑ i ∈ Finset.range N, b i = s 0 () x k := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
    · simp [b]
    intro i _ hi
    simp [b,zero_pow hi]
  have ha := tendsto_finsetSum (Finset.range N) fun i _ => hl i
  rw [hb] at ha
  obtain ⟨C,_,hc⟩ := hs.error
  have hC : Tendsto (fun h : ℝ => C*h^N) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow hN.ne',mul_zero] using (ht.pow N).const_mul C
  have hz : Tendsto (fun h => inner ℂ (e () (n h+k)) (Q h (e () (n h))) -
      ∑ i ∈ Finset.range N, a i h) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hC
    filter_upwards [hc] with h hh
    unfold a
    rw [← RapidModes.expand_entry θ h N hs.nice,← inner_sub_right,← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [e_norm,one_mul]
    exact ((Q h - expand θ N s h).le_opNorm _).trans (by rw [e_norm,mul_one]; exact hh)
  simpa only [sub_add_cancel,zero_add] using hz.add ha

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A L : Map (State d) Y} {p q : Series d} {H : Space d → ℝ}

theorem leading_pair_limit (hp : RapidModes.Represents θ N (pair A L) p) (hN : 0 < N)
    (hn : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (k : lattice d) :
    Tendsto (fun h => inner ℂ (A h (e () (n h+k))) (L h (e () (n h))))
      (𝓝[>] 0) (𝓝 (p 0 () x k)) := by
  simpa only [pair,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right] using
    leading_entry_limit hp hN hn k

def OrthogonalSample (A : Map (State d) Y) (n : ℝ → lattice d) : Prop :=
  ∀ k : lattice d, Tendsto (fun h => inner ℂ (A h (e () (n h+k))) (A h (e () (n h))))
    (𝓝[>] 0) (𝓝 (if k = 0 then 1 else 0))

def EnergySample (A L : Map (State d) Y) (n : ℝ → lattice d) (c : ℝ) : Prop :=
  Tendsto (fun h => ‖L h (e () (n h)) - c • A h (e () (n h))‖) (𝓝[>] 0) (𝓝 0)

theorem gram_of_sample (hp : RapidModes.Represents θ N (pair A A) p) (hN : 0 < N)
    (hn : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (hg : OrthogonalSample A n) :
    p 0 () x = modes (1 : Space d → Angle d → ℝ) () x := by
  have he : modes (1 : Space d → Angle d → ℝ) = oneMode d :=
    mode_constant (fun _ => 1)
  rw [he]
  funext k
  rw [tendsto_nhds_unique (leading_pair_limit hp hN hn k) (hg k)]
  by_cases hk : k = 0
  · simp [hk,oneMode,Symbol.principal]
  have hv : (k : Space d) ≠ 0 := fun h => hk (Subtype.ext h)
  simp [hk,hv,oneMode,Symbol.principal]

theorem energy_of_sample (hp : RapidModes.Represents θ N (pair A A) p)
    (hq : RapidModes.Represents θ N (pair A L) q) (hN : 0 < N)
    (hn : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (hu : p 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (hr : EnergySample A L n (H x)) :
    q 0 () x = modes (fun y _ => H y) () x := by
  obtain ⟨C,_,hc⟩ := bounded_of_gram hp.bounded
  have he : modes (1 : Space d → Angle d → ℝ) = oneMode d :=
    mode_constant (fun _ => 1)
  rw [mode_constant]
  funext k
  let R (h : ℝ) := L h (e () (n h)) - H x • A h (e () (n h))
  have hC : Tendsto (fun h => C * ‖R h‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun h => ‖R h‖) (𝓝[>] 0) (𝓝 0) from hr).const_mul C
  have hz : Tendsto (fun h => inner ℂ (A h (e () (n h+k))) (R h)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hC
    filter_upwards [hc] with h hh
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((A h).le_opNorm _).trans (by rw [e_norm,mul_one]; exact hh)
  have hl := (leading_pair_limit hq hN hn k).sub
    ((leading_pair_limit hp hN hn k).const_mul (H x : ℂ))
  have hv : q 0 () x k - (H x : ℂ) * p 0 () x k = 0 := by
    apply tendsto_nhds_unique hl
    simpa only [R,inner_sub_right,RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_right,RCLike.ofReal_eq_complex_ofReal] using hz
  rw [sub_eq_zero.mp hv,hu,he]
  simp only [oneMode,Symbol.principal,Pi.one_apply,Complex.ofReal_one]
  split <;> simp

end BerryTabor.Polar
