module

public import BerryTabor.MatchingWaveGrowingApprox
public import BerryTabor.MatchingWaveRelativeStep

@[expose] public section


/-!
# Comparing a fixed energy band with a masked short-mode problem
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.GrowingLower

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)

variable {d : ℕ} {a b M r : ℝ} {f : Point d → ℝ} {m : ℕ}
    (A : GrowingLower f) (θ : Offset d) {X Y : ℝ → Spectrum} {B : Band}
    {R : ℝ → Operator d}

def radius (R : ℝ → Operator d) (M K h : ℝ) :=
  (4*M*(2*K)^(d+1)+1)*h^(d+1) + 24*M*A.error θ R h

theorem radius_small
    (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) (M K : ℝ) :
    Tendsto (fun h => A.radius θ R M K h / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hh.const_mul (4*M*(2*K)^(d+1)+1)).add
    ((A.error_zero θ hn).const_mul (24*M))
  rw [mul_zero,mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
  dsimp only [radius]
  rw [pow_succ h]
  field_simp

theorem compare (hd : 0 < d)
    (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hM : 1 ≤ M) (hc : |A.c| ≤ M) (hab : ∀ x ∈ Icc a b, |x| ≤ M)
    (hm : r + (d+1 : ℕ) ≤ (m : ℝ))
    (hr : ∀ (h : ℝ) (hh : h ≠ 0) (n : ℕ),
      ∀ i ∉ balls θ hh r (n+1), 4*M ≤ (f ∘ location θ h) i + A.c)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (R h))
    (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hX : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates ((A.cut m).shortFull f θ h) (Icc a b) (X h))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.general θ R h) (Icc a b) (Y h))
    (hx : WeakPoisson B d X) : WeakPoisson B d Y := by
  obtain ⟨K,hK,hk⟩ := A.short_control θ m
  refine band_stable (S := (A.cut m).shortFull f θ) (T := A.general θ R)
    hd (A.radius_small θ hn M K) hab ?_ hx
  filter_upwards [hX,hY,hk,A.spectral θ hf hs hn,A.relative_small θ hn,
    small,self_mem_nhdsWithin] with h hX' hY' hctrl hspec hR hh (hp : 0 < h)
  have hc' := (A.cut m).shortCoupling_sa θ h
  have hpos (i) : 1 ≤ (f ∘ location θ h) i + A.c := A.pos _
  obtain ⟨L,hl⟩ := weightInverse (basis Unit (lattice d))
    (finite_location θ hf hp.ne') hpos
  let C := (A.cut m).shortCoupling θ h * L
  have heq : (A.cut m).shortFull f θ h =
      relativeSum (basis Unit (lattice d)) (f ∘ location θ h) A.c C :=
    (hl.perturbed _).symm
  have ht : IsSelfAdjoint ((A.cut m).shortFull f θ h) := perturbed_selfAdjoint _ _ hc'
  obtain ⟨D⟩ : Nonempty (DiscreteBasis ((A.cut m).shortFull f θ h)) :=
    (elliptic_spectral θ hf hp.ne' hc').2.2
  obtain ⟨ht',⟨E⟩⟩ := hspec
  rw [heq] at ht hX' D ⊢
  have hm' := zero_lt_one.trans_le hM
  have hδ := (norm_nonneg _).trans (A.error_bound θ R h)
  have hw : 4*M*(2*(K*h))^(d+1) + 24*M*A.error θ R h < A.radius θ R M K h := by
    unfold radius
    rw [← mul_assoc (2:ℝ) K h,mul_pow]
    linarith [pow_pos hp (d+1)]
  have hw' : 0 < A.radius θ R M K h := lt_of_le_of_lt (by positivity) hw
  have he (i) (hi : i ∈ balls θ hp.ne' r (d+1)) :=
    A.shortCoupling_agree θ hh (((mem_balls θ hp.ne' r _ i).mp hi).trans hm) hl
  have hC : ‖C‖ ≤ K*h := (hl.norm _).trans hctrl.2.1
  have hC' : ‖C-C‖ ≤ A.error θ R h := by rw [sub_self,norm_zero]; exact hδ
  have hpC (n : ℕ) := hl.propagates hpos
    (short_propagates θ (fun i => ((A.cut m).nice i).controlled) hp.ne' r n)
  have hpA (n : ℕ) := short_propagates θ (A.controlled hh) hp.ne' r n
  refine ⟨ht,ht',hw',hX',hY',D,E,?_,?_⟩
  · exact near_of_relative _ D _ ht hM hc (hC.trans (hctrl.2.2.trans (by norm_num)))
      (hr h hp.ne') hpC hC hctrl.1 hctrl.2.2 hC' (A.error_bound θ R h) (d+1)
      (fun i hi => (he i hi).symm) hw
  exact near_of_relative _ E _ ht' hM hc hR (hr h hp.ne') hpA hctrl.1 hC hctrl.2.2
    (A.error_bound θ R h) hC' (d+1) he hw

end BerryTabor.Toroidal.RapidModes.GrowingLower
