module

public import BerryTabor.MatchingWaveBand
public import BerryTabor.MatchingWaveStable

@[expose] public section


/-!
# Band-local comparison of unfolded Poisson laws

Each direction of the Laplace inequality only needs one injection into
the complete spectrum of the other operator. This avoids imposing any
matching constraint on levels far outside the chosen window.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P Q : H →ₗ.[ℂ] H} (D : DiscreteBasis P) (E : DiscreteBasis Q)

theorem band_evaluation (B : Band) (p l : Test) (a b e δ : ℝ)
    (m : (D.band a b).read.Label ↪ E.Index)
    (hf : ∀ i, observedFactor B p a b e δ (E.level (m i)) ≤
      observedFactor B l a b e δ ((D.band a b).read.level i)) :
    unfoldedTest p (E.band a b).read B.F δ (B.F e) ≤
      unfoldedTest l (D.band a b).read B.F δ (B.F e) := by
  let t : Finset E.Index := (E.band a b).labels
  let A := t ∪ Finset.univ.map m
  have ht (i) (hi : E.level i ∈ Icc a b) : i ∈ A :=
    Finset.mem_union_left _ (((E.band a b).mem i).mpr hi)
  have hu (i : E.Index) : observedFactor B p a b e δ (E.level i) ≤ 1 := by
    unfold observedFactor
    split_ifs
    · exact (p.factor_mem _).2
    exact le_rfl
  rw [observed_test E _ _ _ _ _ _ A ht]
  apply le_trans (Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.subset_union_right (s₁ := t) (s₂ := Finset.univ.map m))
    (fun _ _ => observed_nonneg _ _ _ _ _ _ _) (fun i _ _ => hu i))
  rw [Finset.prod_map]
  apply Finset.prod_le_prod₀ (fun _ _ => observed_nonneg _ _ _ _ _ _ _)
  intro i _
  exact (hf i).trans_eq (ite_eq_left (((D.band a b).mem _).mp i.property))

variable [CompleteSpace H] {X Y : ℝ → Spectrum} {B : Band}
    {a b M : ℝ} {d : ℕ} {S T : ℝ → H →ₗ.[ℂ] H}

theorem band_stable (hd : 0 < d) {w : ℝ → ℝ}
    (hw : Tendsto (fun h => w h / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hab : ∀ x ∈ Icc a b, |x| ≤ M)
    (hm : ∀ᶠ h : ℝ in 𝓝[>] 0,
      IsSelfAdjoint (S h) ∧ IsSelfAdjoint (T h) ∧ 0 < w h ∧
      Enumerates (S h) (Icc a b) (X h) ∧ Enumerates (T h) (Icc a b) (Y h) ∧
      ∃ (D : DiscreteBasis (S h)) (E : DiscreteBasis (T h)),
        NearBand D (T h) M (w h) ∧ NearBand E (S h) M (w h))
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
    obtain ⟨hs,ht,hpos,hX,hY,D,E,hde,hed⟩ := hh
    obtain ⟨m,hm⟩ := band_embedding D E hs ht hpos hde hab
    obtain ⟨k,hk⟩ := band_embedding E D ht hs hpos hed hab
    rw [Enumerates.test_eq D hs hX,Enumerates.test_eq E ht hY,Enumerates.test_eq D hs hX]
    exact ⟨band_evaluation E D B u p a b e _ k (fun j =>
      (observed_bracket hp hl hu hf (hlocal _ _ ((abs_sub_comm _ _).trans_le (hk j)))).1),
      band_evaluation D E B p l a b e _ m
        (fun i => (observed_bracket hp hl hu hf (hlocal _ _ (hm i))).2)⟩
  have hlo := average_mono (hj.mono fun _ h => h.mono fun _ h' => h'.1) he
  have hhi := average_mono (hj.mono fun _ h => h.mono fun _ h' => h'.2) he
  filter_upwards [hlo,hhi,Metric.tendsto_nhds.mp (ha l) _ he,
    Metric.tendsto_nhds.mp (ha u) _ he] with h h1 h2 h3 h4
  rw [Real.dist_eq,abs_lt] at h3 h4 ⊢
  rw [abs_lt] at hpl hpu
  constructor <;> linarith only [h1,h2,h3.1,h3.2,h4.1,h4.2,hpl.1,hpl.2,hpu.1,hpu.2]

end BerryTabor.Toroidal
