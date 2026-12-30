module

public import BerryTabor.RephaseProfile
public import BerryTabor.DivisionLinear
public import BerryTabor.RareHadamard

@[expose] public section


/-!
# Exact division of the transfer error by the semiclassical parameter

The quotient stays in the union of the two amplitude supports. No
enlargement in the time variable or in physical space is needed.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p : E d × E d → E d}
    {t : ℝ} {a : E d × E d} {G : Patch q p a t} {W : Window G}

theorem divide_time {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : ℝ × X → ℂ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, f (0,x) = 0) :
    ∃ b : ℝ × X → ℂ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ tsupport f ∧
      ∀ u, f u = (u.1 : ℂ) * b u := by
  let g (z : X × ℝ) := f (z.2,z.1)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_snd.prodMk contDiff_fst)
  let b (u : ℝ × X) := Hadamard.quotient g (u.2,u.1) 1
  have hb : ContDiff ℝ ∞ b :=
    ((Hadamard.quotient_smooth hg).comp
      (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const
  have he (u : ℝ × X) : f u = (u.1 : ℂ) * b u := by
    have hh := Hadamard.quotient_eq hg u.2 u.1
    have hm := (Hadamard.quotient g (u.2,u.1)).map_smul u.1 (1:ℝ)
    rw [smul_eq_mul,mul_one,Complex.real_smul] at hm
    unfold b
    rw [← hm]
    change f u = _
    rw [hh]
    simp [g,hz]
  refine ⟨b,hb,closure_minimal ?_ (isClosed_tsupport _),he⟩
  rintro ⟨h,x⟩ hu
  by_contra hn
  have hc : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  have hz' : ∀ᶠ t : ℝ in 𝓝 h, f (t,x) = 0 :=
    (hc.continuousAt (x := h)).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hb' : ∀ᶠ t : ℝ in 𝓝 h, b (t,x) ≠ 0 :=
    (hb.continuous.comp hc).continuousAt.eventually_ne hu
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] h, t ≠ 0 := by
    by_cases h0 : h = 0
    · subst h
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨hr,hr'⟩,hr₀⟩ := (((hz'.and hb').filter_mono nhdsWithin_le_nhds).and ht).exists
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀) hr' ((he (r,x)).symm.trans hr)

theorem divide_column (A N : W.Column) (hz : ∀ y : Point d, N.a (0,y) = A.a (0,y)) :
    ∃ E : W.Column, tsupport E.a ⊆ tsupport A.a ∪ tsupport N.a ∧
      (∀ u, A.a u - N.a u = (u.1 : ℂ) * E.a u) ∧
      ∀ h : ℝ, ∀ I x, state G.S t A.a h I x =
        state G.S t N.a h I x + (h:ℂ) * state G.S t E.a h I x := by
  obtain ⟨b,hb,hi,he⟩ := divide_time (A.smooth.sub N.smooth)
    (fun x => sub_eq_zero.mpr (hz x).symm)
  have hs : tsupport b ⊆ tsupport A.a ∪ tsupport N.a := by
    refine hi.trans ?_
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro u hu
    by_contra hn
    have h₁ := image_eq_zero_of_notMem_tsupport (f := A.a) (x := u) fun h => hn (.inl h)
    have h₂ := image_eq_zero_of_notMem_tsupport (f := N.a) (x := u) fun h => hn (.inr h)
    exact hu (by simp [h₁,h₂])
  let E : W.Column := ⟨b,hb,(A.compact.union N.compact).of_isClosed_subset
    (isClosed_tsupport _) hs,hs.trans (union_subset A.inside N.inside)⟩
  refine ⟨E,hs,he,fun h I x => ?_⟩
  rw [← sub_eq_iff_eq_add',state,state,state,← integral_const_mul,
    ← integral_sub (A.integrable_wave _ _ _) (N.integrable_wave _ _ _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [Left.wave,Left.wave,Left.wave,← sub_mul,he,mul_assoc]

theorem divide_vector (A N : W.Column) (hz : ∀ y : Point d, N.a (0,y) = A.a (0,y)) :
    ∃ E : W.Column, tsupport E.a ⊆ tsupport A.a ∪ tsupport N.a ∧
      ∀ h : ℝ, ∀ I, A.normalizedVector h I =
        N.normalizedVector h I + h • E.normalizedVector h I := by
  obtain ⟨E,hi,_,he⟩ := divide_column A N hz
  refine ⟨E,hi,fun h I => ?_⟩
  apply Lp.ext
  filter_upwards [A.eval_ae h I,N.eval_ae h I,E.eval_ae h I,
    Lp.coeFn_add (N.normalizedVector h I) (h • E.normalizedVector h I),
    Lp.coeFn_smul h (E.normalizedVector h I)] with x ha hn hu hv hw
  rw [ha,hv,Pi.add_apply,hn,hw,Pi.smul_apply,hu,Complex.real_smul,he,mul_add,mul_left_comm]

end BerryTabor.Canonical.Transport.Rephase
