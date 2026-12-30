module

public import BerryTabor.LocalProductColumns

@[expose] public section


/-!
# Diagonal density on the entire phase window

The diagonal pairing admits a limit along every moving action vector,
with no injectivity restriction on its configuration projection.
A proportionality identity on the critical graph therefore gives an
estimate in the physical norm.
-/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {S : E d × E d → ℝ} {a c : Input d → ℂ}
    {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}
    {I : ℝ → E d} {x : E d}

theorem continuous_diagonal {b : Input d → ℂ} (hb : Continuous b) (hk : HasCompactSupport b)
    (hi : Tendsto I (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun h => ∫ y, b (h,y,I h,I h)) (𝓝[>] 0) (𝓝 (∫ y, b (0,y,x,x))) := by
  let K := (fun z : Input d => z.2.1) '' tsupport b
  have hc : IsCompact K := hk.image (continuous_fst.comp continuous_snd)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hb.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => |C|)
  · exact Eventually.of_forall fun h =>
      (hb.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine Eventually.of_forall fun h => ?_
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      by_cases ht : (h,y,I h,I h) ∈ tsupport b
      · exact (hC _ ht).trans (le_abs_self _)
      rw [image_eq_zero_of_notMem_tsupport ht,norm_zero]
      exact abs_nonneg _
    have ht : (h,y,I h,I h) ∉ tsupport b := fun he => hy ⟨_,he,rfl⟩
    rw [indicator_of_notMem hy,image_eq_zero_of_notMem_tsupport ht,norm_zero]
  · exact (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
  filter_upwards with y
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact hb.continuousAt.tendsto.comp
    (hh.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hi.prodMk_nhds hi)))

namespace Window.Column

def normalizedVector (C : W.Column) (h : ℝ) (x : E d) :=
  vector G.smooth C.smooth C.compact t h x

open Classical in
def onGraph (C : W.Column) (x y : E d) :=
  if _ : (y,x) ∈ G.D then C.a (0,q (G.z (y,x)),y,x) else 0

def pairingLimit (C D : W.Column) (x : E d) :=
  ∫ y, conj (C.onGraph x y) * D.onGraph x y

theorem limit (C D : W.Column) (hi : Tendsto I (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun h => inner ℂ (C.normalizedVector h (I h)) (D.normalizedVector h (I h)))
      (𝓝[>] 0) (𝓝 (C.pairingLimit D x)) := by
  classical
  obtain ⟨b,hb,hk,hz,hf,hg⟩ := pair_supported (q := q) (p := p) (z := G.z)
    G.smooth G.pos C.smooth D.smooth C.compact D.compact
  have he : C.pairingLimit D x = ∫ y, b (0,y,x,x) := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : (y,x) ∈ G.D
    · rw [hg _ (G.good _ hy)]
      simp [onGraph,hy]
    have hz' (u : E d) : C.a (0,u,y,x) = 0 := by
      by_contra hu
      exact hy (W.enlarge.inside _ (C.inside (subset_closure hu)))
    rw [hz _ (fun v => by simp [weight,hz'])]
    simp [onGraph,hy]
  rw [he]
  refine (continuous_diagonal hb.continuous hk hi).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  symm
  have ht := normalized_inner G.smooth C.smooth C.compact D.smooth D.compact
    G.pos hh (I h) (I h) (hf h hh (I h) (I h))
  simpa only [normalizedVector,pairedIntegral,sub_self,Bilinear.oscillation,
    Complex.ofReal_zero,mul_zero,zero_mul,zero_div,Complex.exp_zero,mul_one] using ht

end Window.Column
end BerryTabor.Canonical
