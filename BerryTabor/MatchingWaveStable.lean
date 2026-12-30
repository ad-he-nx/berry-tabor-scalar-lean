module

public import BerryTabor.MatchingWaveBracket
public import BerryTabor.RarePhase

@[expose] public section


/-!
# Stability under perturbations smaller than the local scale

Only the perturbing operator norm relative to the mean spacing tends
to zero. There is no lower bound for individual level gaps, and no
moment bound is used in the Laplace comparison.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology

variable {B : Band} {X Y : ℝ → Spectrum} {a b : ℝ} {d : ℕ}

theorem average_mono {p q : Test}
    (h : ∀ᵐ e ∂B.μ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      unfoldedTest p (X h) B.F (h^d) (B.F e) ≤ unfoldedTest q (Y h) B.F (h^d) (B.F e))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      unfoldedAverage B p (X h) (h^d) ≤ unfoldedAverage B q (Y h) (h^d) + ε := by
  let f (h e : ℝ) := unfoldedTest p (X h) B.F (h^d) (B.F e)
  let g (h e : ℝ) := unfoldedTest q (Y h) B.F (h^d) (B.F e)
  let z (h e : ℝ) := max (f h e - g h e) 0
  have hf h : Integrable (f h) B.μ := unfolded_integrable _ _ _ _
  have hg h : Integrable (g h) B.μ := unfolded_integrable _ _ _ _
  have hz h : Integrable (z h) B.μ := ((hf h).sub (hg h)).sup (integrable_const 0)
  have hc : ∀ᵐ e ∂B.μ, Tendsto (fun u => z u e) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h] with e he
    apply tendsto_const_nhds.congr'
    exact he.mono (fun _ hh => (max_eq_right (sub_nonpos.mpr hh)).symm)
  have hu (h e) : ‖z h e‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ z h e from le_max_right _ _)]
    exact max_le ((sub_le_self _ (unfoldedTest_mem _ _ _ _ _).1).trans
      (unfoldedTest_mem _ _ _ _ _).2) zero_le_one
  have ht : Tendsto (fun h => ∫ e, z h e ∂B.μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (μ := B.μ)
      (F := z) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (.of_forall fun h => (hz h).aestronglyMeasurable)
      (.of_forall fun h => .of_forall (hu h)) (integrable_const _) hc
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with h hh
  rw [unfoldedAverage_eq,unfoldedAverage_eq]
  have hi := integral_mono (hf h) ((hg h).add (hz h)) (show f h ≤ g h + z h from by
    intro e
    change f h e ≤ g h e + z h e
    have := (show f h e-g h e ≤ z h e from le_max_left _ _)
    linarith)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hg h) (hz h)] at hi
  exact hi.trans (add_le_add le_rfl (le_of_lt hh))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : ℝ → H →ₗ.[ℂ] H}

theorem Enumerates.test_eq {T : H →ₗ.[ℂ] H} (D : DiscreteBasis T)
    (ht : IsSelfAdjoint T) {Z : Spectrum} (hz : Enumerates T (Icc a b) Z)
    (F : ℝ → ℝ) (p : Test) (δ y : ℝ) :
    unfoldedTest p Z F δ y = unfoldedTest p (D.band a b).read F δ y := by
  rw [← Counting.translate_lap, ← Counting.translate_lap,
    Counting.translate_eq (hz.unique (D.enumerates a b ht))]

theorem matched_stable (hd : 0 < d) {w : ℝ → ℝ}
    (hw : Tendsto (fun h => w h / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hm : ∀ᶠ h : ℝ in 𝓝[>] 0,
      IsSelfAdjoint (P h) ∧ IsSelfAdjoint (Q h) ∧
      Enumerates (P h) (Icc a b) (X h) ∧ Enumerates (Q h) (Icc a b) (Y h) ∧
      ∃ (D : DiscreteBasis (P h)) (E : DiscreteBasis (Q h)) (m : D.Index ≃ E.Index),
        ∀ i, |D.level i - E.level (m i)| ≤ w h)
    (hx : WeakPoisson B d X) : WeakPoisson B d Y := by
  apply PoissonLimit.weak
  have ha := limit_of_weak hx
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨l,u,n,η,hη,hp,hl,hu,hpl,hpu,hf⟩ := test_bracket p he
  have hj : ∀ᵐ e ∂B.μ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      unfoldedTest u (X h) B.F (h^d) (B.F e) ≤ unfoldedTest p (Y h) B.F (h^d) (B.F e) ∧
      unfoldedTest p (Y h) B.F (h^d) (B.F e) ≤ unfoldedTest l (X h) B.F (h^d) (B.F e) := by
    filter_upwards [local_displacements B hd hw a b (Nat.cast_nonneg n) hη] with e hloc
    filter_upwards [hm,hloc] with h hh hlocal
    obtain ⟨hs,ht,hX,hY,D,E,m,hclose⟩ := hh
    rw [Enumerates.test_eq D hs hX,Enumerates.test_eq E ht hY,Enumerates.test_eq D hs hX]
    exact matched_evaluation D E B p l u a b e _ m
      (fun i => observed_bracket hp hl hu hf (hlocal _ _ (hclose i)))
  have hlo := average_mono (hj.mono fun _ h => h.mono fun _ h' => h'.1) he
  have hhi := average_mono (hj.mono fun _ h => h.mono fun _ h' => h'.2) he
  filter_upwards [hlo,hhi,Metric.tendsto_nhds.mp (ha l) _ he,
    Metric.tendsto_nhds.mp (ha u) _ he] with h h1 h2 h3 h4
  rw [Real.dist_eq,abs_lt] at h3 h4 ⊢
  rw [abs_lt] at hpl hpu
  constructor <;> linarith only [h1,h2,h3.1,h3.2,h4.1,h4.2,hpl.1,hpl.2,hpu.1,hpu.2]

variable {κ : Type} (b₀ : HilbertBasis κ ℂ H) (q : ℝ → κ → ℝ)
    {A C : ℝ → H →L[ℂ] H}

theorem perturbed_stable (hd : 0 < d)
    (ha : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ R : ℝ, {i | q h i ≤ R}.Finite)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (A h) ∧ IsSelfAdjoint (C h))
    (hn : Tendsto (fun h => ‖C h-A h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hX : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (perturbed b₀ (q h) (A h)) (Icc a b) (X h))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (perturbed b₀ (q h) (C h)) (Icc a b) (Y h))
    (hx : WeakPoisson B d X) : WeakPoisson B d Y := by
  let w (h) := ‖C h-A h‖ + h * h^d
  have hw : Tendsto (fun h => w h / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply (show Tendsto (fun h => ‖C h-A h‖/h^d + h) (𝓝[>] 0) (𝓝 0) by
      simpa using hn.add hh).congr'
    filter_upwards [self_mem_nhdsWithin] with h hp
    have hp' : 0 < h := hp
    rw [show w h = _ from rfl,add_div,mul_div_cancel_right₀ _ (pow_pos hp' _).ne']
  refine matched_stable (P := fun h => perturbed b₀ (q h) (A h))
    (Q := fun h => perturbed b₀ (q h) (C h)) (a := a) (b := b) hd hw ?_ hx
  filter_upwards [ha,hs,hX,hY,self_mem_nhdsWithin] with h hq hs' hx' hy' hp
  have hP := perturbed_selfAdjoint b₀ (q h) hs'.1
  have hQ := perturbed_selfAdjoint b₀ (q h) hs'.2
  obtain ⟨D⟩ := perturbed_discrete b₀ hq hs'.1
  obtain ⟨E⟩ := perturbed_discrete b₀ hq hs'.2
  have hp' : 0 < h := hp
  have hε : ‖C h-A h‖ < w h := lt_add_of_pos_right _ (by positivity)
  have hε' : ‖A h-C h‖ < w h := by rw [norm_sub_rev]; exact hε
  exact ⟨hP,hQ,hx',hy',D,E,D.matching E hP hQ ((norm_nonneg _).trans_lt hε)
    (within_perturbed _ _ hε) (within_perturbed _ _ hε')⟩

end BerryTabor.Toroidal
