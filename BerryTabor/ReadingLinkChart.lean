module

public import BerryTabor.ReadingLinkSlots
public import BerryTabor.ReadingLinkCovered
public import BerryTabor.FiberIntegrate

@[expose] public section


/-! # Exact nonlinear change of the configuration coordinate in a packet overlap -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open MeasureTheory Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {f g F : E d → E d} {A : Arena d → ℂ}
def physicalMap (f : E d → E d) (v : Arranged d) := f v.2
variable (c : Fiber.Chart (physicalMap f))
def recharted (A : Arena d → ℂ) := c.pull (A ∘ restore) ∘ arrange
def shiftConfig (f : E d → E d) (u:Arena d) : Arena d := (u.1,u.2.1,f u.2.2.1,u.2.2.2)

theorem rechart_props (hc : HasCompactSupport A) (ha : ContDiff ℝ ∞ A)
    (hi : tsupport (A ∘ restore) ⊆ c.domain) :
    ContDiff ℝ ∞ (recharted c A) ∧ HasCompactSupport (recharted c A) ∧
    tsupport (recharted c A) ⊆ shiftConfig f '' tsupport A := by
  have hs := support_reorder hc arranged_smooth.continuous (g:=restore) (fun _ => rfl)
  have hk : HasCompactSupport (A ∘ restore) :=
    (hc.image arranged_smooth.continuous).of_isClosed_subset (isClosed_tsupport _) hs
  have hk' := c.compact_pull hk hi
  have hb := support_reorder hk' restore_smooth.continuous (g:=arrange) (fun _=>rfl)
  refine ⟨(c.smooth_pull hk hi (ha.comp restore_smooth)).comp arranged_smooth,
    (hk'.image restore_smooth.continuous).of_isClosed_subset (isClosed_tsupport _) hb,?_⟩
  intro u hu
  obtain ⟨w,hw,rfl⟩:= hb hu
  obtain ⟨v,hv,rfl⟩:= closure_minimal (c.support_pull _) (c.image_compact hk hi).isClosed hw
  obtain ⟨r,hr,rfl⟩:= hs hv
  rw [c.eqn]
  exact ⟨r,hr,rfl⟩

variable {q p Q P : E d × E d → E d} {t s : ℝ} {a b : E d × E d}
    (G : Patch q p a t) (H : Patch Q P b s)

theorem rechart_value (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport A) (ha : ContDiff ℝ ∞ A)
    (hi : tsupport (A ∘ restore) ⊆ c.domain)
    (he : ∀ u ∈ tsupport A,g u.2.2.1 = F (f u.2.2.1)) (h : ℝ) (I J : E d) :
    value (delta (moved f G.S t) (moved g H.S s)) A h I J =
    value (delta (phase G.S t) (moved F H.S s)) (recharted c A) h I J := by
  have hl : ContDiff ℝ ∞ (phase G.S t) := moved_smooth (f:=id) contDiff_id G.smooth t
  obtain ⟨hd,hk,_⟩ := rechart_props c hc ha hi
  rw [arranged_value (delta_smooth (moved_smooth hf G.smooth t) (moved_smooth hg H.smooth s)) ha hc,
      arranged_value (delta_smooth hl (moved_smooth hF H.smooth s)) hd hk]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with z
  let T (w:E d) := Nonstationary.wave (slice (delta (phase G.S t) (moved F H.S s)) (h,I,J)) h (y,w,z)
  refine Eq.trans ?_ (c.change hi ((h,I,J),y,z) T)
  apply integral_congr_ae
  filter_upwards with x
  let u:Arena d := ((h,I,J),y,x,z)
  change A u * _ = A u * T (f x)
  by_cases h0:A u=0
  · rw [h0,zero_mul,zero_mul]
  have hgf : g x = F (f x) := he u (subset_closure h0)
  simp only [T,Nonstationary.wave,slice,delta,moved,Function.comp_apply,change,hgf]
end BerryTabor.Canonical.Transport.Integral
