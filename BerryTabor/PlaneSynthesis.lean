module

public import BerryTabor.PlaneAction

@[expose] public section


/-! # The cut operator as a Bochner integral of vectors in physical space -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

variable {h : ℝ} (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (hh : 0 < h)

def vector (s : E d) : PhysicalSpace d :=
  (Morse.bundled (compact_profile ka hh) (smooth_profile ha h) s).toLp 2

set_option maxHeartbeats 800000 in
theorem vector_ae (s : E d) : ⇑(vector ha ka hh s) =ᵐ[volume] fun x => profile a h (s,x) :=
  (Morse.bundled (compact_profile ka hh) (smooth_profile ha h) s).coeFn_toLp (p := 2) (by norm_num)

theorem continuous_vector : Continuous (vector ha ka hh) :=
  SchwartzMap.continuous_toLp.comp (Morse.continuous_bundled _ _)

theorem compact_vector : HasCompactSupport (vector ha ka hh) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((compact_profile ka hh).image continuous_fst) ?_
  intro s hs
  by_contra ht
  apply hs
  apply Lp.ext
  filter_upwards [vector_ae ha ka hh s, Lp.coeFn_zero ℂ 2 (volume : Measure (E d))]
    with x hx h0
  rw [hx,h0]
  exact image_eq_zero_of_notMem_tsupport (fun hz => ht ⟨(s,x),hz,rfl⟩)

def term (u : Amp d) (s : E d) : PhysicalSpace d :=
  (𝓕 u) s • vector ha ka hh s

theorem continuous_term (u : Amp d) : Continuous (term ha ka hh u) :=
  (𝓕 u).continuous.smul (continuous_vector ha ka hh)

theorem compact_term (u : Amp d) : HasCompactSupport (term ha ka hh u) :=
  HasCompactSupport.of_support_subset_isCompact (compact_vector ha ka hh) (by
    intro x hx
    exact subset_closure (show vector ha ka hh x ≠ 0 from fun e => hx (by simp [term,e])))

theorem integrable_term (u : Amp d) : Integrable (term ha ka hh u) :=
  (continuous_term ha ka hh u).integrable_of_hasCompactSupport (compact_term ha ka hh u)

theorem synthesis (u : Amp d) {v : E d → ℂ} (hv : MemLp v 2 volume)
    (he : ∀ x, Left.action a h x u = v x) :
    (∫ s, term ha ka hh u s) = hv.toLp v := by
  apply ext_inner_left ℂ
  intro w
  refine (SchwartzMap.denseRange_toLpCLM (E := E d) (F := ℂ)
    (μ := volume) (p := 2) (by simp)).induction_on w
    (p := fun z => inner ℂ z (∫ s, term ha ka hh u s) = inner ℂ z (hv.toLp v))
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro g
  change inner ℂ (g.toLp 2) _ = inner ℂ (g.toLp 2) _
  let f (s x : E d) := (𝓕 u) s * profile a h (s,x) * starRingEnd ℂ (g x)
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry f) :=
      (((𝓕 u).continuous.comp continuous_fst).mul (smooth_profile ha h).continuous).mul
        (continuous_star.comp (g.continuous.comp continuous_snd))
    apply hc.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (compact_profile ka hh) ?_
    rintro ⟨s,x⟩ hx
    exact subset_closure (show profile a h (s,x) ≠ 0 from fun e => hx (by simp [Function.uncurry,f,e]))
  rw [← integral_inner (integrable_term ha ka hh u)]
  trans ∫ s, ∫ x, f s x
  · apply integral_congr_ae
    filter_upwards with s
    rw [term,inner_smul_right,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp (p := 2) (by norm_num),vector_ae ha ka hh s] with x hx hy
    rw [hx,hy,RCLike.inner_apply]
    exact (mul_assoc _ _ _).symm
  rw [integral_integral_swap hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp (p := 2) (by norm_num),hv.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply,← he x,action ha ka hh,← integral_mul_const]

end BerryTabor.Canonical.Transport.Plane
