module

public import BerryTabor.SpanFrame

@[expose] public section


/-!
# Single-column sampling forces the Schur means

A single moving lattice sample at each action detects the first surviving
coefficient. The diagonal is a norm square, so the approximation only
needs to attain half the symbol precision.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal
open DiagonalTest

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d N m : ℕ} {D : Set (Space d)} {θ : Offset d}
    {A L : Map (State d) Y} {p q s : Series d}

theorem sampled_diagonal {S : Family (Operator d)}
    (hs : RapidModes.Represents θ N S s) (ho : IsOpen D)
    (ht : ∀ x ∈ D, ∃ n : ℝ → lattice d, Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
      ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
        ‖inner ℂ (e () (n h)) (S h (e () (n h)))‖ ≤ B*h^N) :
    ∀ i < N, ∀ x ∈ D, s i () x 0 = 0 := by
  obtain ⟨C,hC,hc⟩ := hs.error
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi x hx
    obtain ⟨n,hn,B,hb⟩ := ht x hx
    let a (j : ℕ) (h : ℝ) :=
      if j < i then (0 : ℂ) else s j () (mid θ h 0 () (n h)) 0
    have ha (j) : Tendsto (a j) (𝓝[>] (0:ℝ)) (𝓝 (s j () x 0)) := by
      by_cases hj : j < i
      · simp only [a,hj,ite_true,ih j hj (by omega) x hx]
        exact tendsto_const_nhds
      simp only [a,hj,ite_false]
      exact ((((hs.nice j).good 0).smooth ()).continuous.continuousAt.tendsto.comp hn)
    refine leading_zero (C := C+B) hi ha (fun j hj _ => by simp [a,hj]) ?_
    filter_upwards [hc,hb,hn.eventually (ho.mem_nhds hx)] with h hc hb hy
    have he (j) : a j h = s j () (mid θ h 0 () (n h)) 0 := by
      unfold a
      split
      · exact (ih j (by assumption) (by omega) _ hy).symm
      rfl
    simp_rw [he]
    rw [← RapidModes.expand_entry θ h N hs.nice,add_zero,add_mul]
    refine (norm_le_norm_sub_add _ (inner ℂ _ _)).trans (add_le_add ?_ hb)
    rw [norm_sub_rev,← inner_sub_right,← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [e_norm,one_mul]
    exact ((S h - expand θ N s h).le_opNorm _).trans (by rw [e_norm,mul_one]; exact hc)

theorem SampleSpan.identities (h : SampleSpan m D θ A L) (ha : small 0 A)
    (hp : RapidModes.Represents θ N (pair A A) p)
    (hq : RapidModes.Represents θ N (pair A L) q)
    (hs : RapidModes.Represents θ N (pair L L) s)
    (hu : UnitOn p D) (ho : IsOpen D) (hm : m ≤ N) (hn : N ≤ m+m) :
    ∀ i < N, ∀ x ∈ D, schurJet N m p q s i () x 0 = 0 := by
  apply sampled_diagonal (schur_rep hp hq hs m) ho
  intro x hx
  obtain ⟨n,ht,B,hB,hb⟩ := h.defect_bound ha hp hu hm hx
  refine ⟨n,ht,B^2,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t hh (ht : 0 < t) (ht' : t < 1)
  rw [schur_square,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [mul_pow,← pow_mul,Nat.mul_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht'.le hn) (sq_nonneg _)

theorem SampleSpan.means (h : SampleSpan m D θ A L) (ha : small 0 A)
    (hp : RapidModes.Represents θ N (pair A A) p)
    (hq : RapidModes.Represents θ N (pair A L) q)
    (hs : RapidModes.Represents θ N (pair L L) s)
    (hu : UnitOn p D) (ho : IsOpen D) (hm : m ≤ N) (hn : N ≤ m+m) :
    meanTest D N (schurJet N m p q s) := by
  intro i hi
  have he := h.identities ha hp hq hs hu ho hm hn i hi
  have hz : (fun x => (schurJet N m p q s i () x 0).re) =ᵐ[volume.restrict D]
      (fun _ => (0:ℝ)) :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx => by simp [he x hx]
  exact ⟨(integrable_zero _ _ _).congr hz.symm, by rw [integral_congr_ae hz,integral_zero]⟩

end BerryTabor.Polar
