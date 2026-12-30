module

public import BerryTabor.ReadingLink

@[expose] public section


/-! # Isolating the configuration variable in a product of packets -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open MeasureTheory Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff

abbrev Slots (d : ℕ) := PairBase d × E d × E d
abbrev Arranged (d : ℕ) := Slots d × E d

variable {d : ℕ}

def arrange (u : Arena d) : Arranged d := ((u.1,u.2.1,u.2.2.2),u.2.2.1)
def restore (u : Arranged d) : Arena d := (u.1.1,u.1.2.1,u.2,u.1.2.2)

theorem arranged_smooth : ContDiff ℝ ∞ (arrange (d := d)) := by unfold arrange; fun_prop
theorem restore_smooth : ContDiff ℝ ∞ (restore (d := d)) := by unfold restore; fun_prop

theorem support_reorder {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {a : X → ℂ} (ha : HasCompactSupport a) {f : X → Y} {g : Y → X}
    (hf : Continuous f) (he : Function.RightInverse g f) :
    tsupport (a ∘ g) ⊆ f '' tsupport a := by
  refine closure_minimal ?_ (ha.image hf).isClosed
  exact fun y hy => ⟨g y,subset_closure hy,he y⟩

theorem arranged_integral (g : Integration d → ℂ) (hc : Continuous g) (hk : HasCompactSupport g) :
    (∫ v, g v) = ∫ y, ∫ z, ∫ x, g (y,x,z) := by
  have hh : Integrable g (volume : Measure (Integration d)) := hc.integrable_of_hasCompactSupport hk
  rw [Measure.volume_eq_prod] at hh
  rw [Measure.volume_eq_prod,integral_prod g hh]
  apply integral_congr_ae
  filter_upwards with y
  have hu : Continuous (fun w : E d × E d => g (y,w)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun w : E d × E d => g (y,w)) volume := by
    apply hu.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd) ?_
    exact fun z hz => ⟨(y,z),subset_closure hz,rfl⟩
  rw [Measure.volume_eq_prod] at hi
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  exact integral_integral_swap hi

theorem arranged_value {φ : Arena d → ℝ} {a : Arena d → ℂ}
    (hp : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (h : ℝ) (I J : E d) :
    value φ a h I J =
      (∫ y, ∫ z, ∫ x, a ((h,I,J),y,x,z) *
        Nonstationary.wave (slice φ (h,I,J)) h (y,x,z)) / (h:ℂ)^d := by
  let p := (h,I,J)
  let g (v : Integration d) := slice a p v * Nonstationary.wave (slice φ p) h v
  have h₁ : Continuous g := ((family ha).smooth p).continuous.mul
      (Nonstationary.wave_smooth ((family hp).smooth p) h).continuous
  have h₂ : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd) ?_
    intro v hv
    exact ⟨(p,v),subset_closure (left_ne_zero_of_mul hv),rfl⟩
  exact congrArg (· / (h:ℂ)^d) (arranged_integral g h₁ h₂)

end BerryTabor.Canonical.Transport.Integral
