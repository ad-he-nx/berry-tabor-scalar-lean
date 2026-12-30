module

public import BerryTabor.OverlapFinite
public import BerryTabor.TransverseCombine
public import BerryTabor.UniformJet
public import BerryTabor.CanonicalAngularExpansion
public import BerryTabor.StationaryProfileFast
public import BerryTabor.StationaryModeWeight
public import BerryTabor.RareFastFourier

@[expose] public section


/-!
# Rapid Weyl coefficients for a finite sum of mixed integrals

The only error measured before angular summation is a single scalar
bound on the difference between the physical entry and the sum of
localized oscillatory integrals.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary Toroidal IntegralActions
open Rare.Box (Label)
open scoped ContDiff
variable {d n N : ℕ}

namespace AngularOutput
variable (R : AngularOutput d)

def series := angularExpansion R.smooth R.compact

def base (d : ℕ) : E d →L[ℝ] PairBase d :=
  (0 : E d →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))

def coefficients : Polar.Series d :=
  fun j _ x k => R.series.coeff j x ((integerAction d).symm k)

theorem fast (j : ℕ) :
    PhaseShift.Fast (fun k : lattice d => fun x => R.series.coeff j x ((integerAction d).symm k)) := by
  let T := (Profile.start R.smooth R.compact).iter j
  have hh := Profile.fast_power ((T.fast motion motion_norm).comp (base d)) j
  convert! hh using 1
  funext k x
  simp only [series,angularExpansion,Profile.expansion,Profile.coeff,Profile.val,
    zero_smul,add_zero,Profile.mode,Profile.factor,Equiv.apply_symm_apply]
  rfl

theorem supported (j : ℕ) :
    ∃ K : Set (E d), IsCompact K ∧ ∀ x ∉ K, ∀ w, R.series.coeff j x w = 0 := by
  let T := (Profile.start R.smooth R.compact).iter j
  refine ⟨(fun u : PairBase d => u.2.1) '' T.L,T.bound.image continuous_snd.fst,?_⟩
  intro x hx w
  have hn : Canonical.center x ∉ T.L := fun he => hx ⟨_,he,rfl⟩
  have hz := T.inactive_mode motion (integerAction d w) hn
  rw [Profile.mode,Equiv.symm_apply_apply] at hz
  simp only [series,angularExpansion,Profile.expansion,Profile.coeff,Profile.val,
    zero_smul,add_zero]
  dsimp only [T] at hz
  rw [hz,zero_div,mul_zero]

theorem rapid (j : ℕ) : RapidModes (R.coefficients j) := by
  obtain ⟨U,hU,hs⟩ := R.supported j
  refine ⟨fun k => ⟨fun _ => (R.fast j).smooth k,fun _ => ?_⟩,fun n N => ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact hU
      fun x hx => by_contra fun hn => hx (hs x hn _)
  · obtain ⟨B,hB,hb⟩ := (R.fast j).bound n N
    refine ⟨∑' k, ‖B k‖,tsum_nonneg (fun _ => norm_nonneg _),fun _ x k => ?_⟩
    exact (hb k x).trans ((le_abs_self (B k)).trans
      (hB.norm.le_tsum k (fun i _ => norm_nonneg _)))

theorem uniform (j : ℕ) : RapidModes.Uniform (R.coefficients j) := by
  obtain ⟨U,hU,hs⟩ := R.supported j
  exact fun _ => ⟨U,hU,fun _ x hx => hs x hx _⟩

theorem leading (x : E d) (w : Label d) :
    R.coefficients 0 () x (integerAction d w) =
      FourierTransform.fourier (Morse.bundled R.compact R.smooth (0,x,x)) (integerAction d w) := by
  rw [coefficients,Equiv.symm_apply_apply,series,angularExpansion_zero]

theorem value (θ : Offset d) {h : ℝ} (hh : 0 < h) (z w : Label d) :
    R.evaluate h (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z) =
      R.series.value h (Stationary.midpoint θ h z w) w :=
  (angularExpansion_value R.smooth R.compact θ hh z w).symm

end AngularOutput

def result (f : Fin n → Term d) : AngularOutput d :=
  AngularOutput.combine (fun i => (f i).result)

theorem Decomposition.jet {θ : Offset d} {X : ℝ → Label d → Label d → ℂ}
    {f : Fin n → Term d} (h : Decomposition N θ X f) :
    Polar.UniformJet N θ X (result f).coefficients := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨B,hB,hb,he⟩ := (result f).series.error (N+Polar.loss d)
  refine ⟨C+∑' w, B w,add_nonneg hC (tsum_nonneg hb),?_⟩
  filter_upwards [hc,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t ht (hp : 0 < t) (hl : t < 1) z w
  have hv := ht z w
  simp_rw [Term.eval _ t hp] at hv
  rw [← AngularOutput.combine_eval] at hv
  change ‖X t z w - (result f).evaluate t _ _‖ ≤ _ at hv
  rw [AngularOutput.value _ θ hp] at hv
  have hu : Polar.complexEntry (N+Polar.loss d) θ (result f).coefficients t z w =
        ∑ i ∈ Finset.range (N+Polar.loss d), (t:ℂ)^i *
          (result f).series.coeff i (Stationary.midpoint θ t z w) w := by
    unfold Polar.complexEntry
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AngularOutput.coefficients,Equiv.symm_apply_apply,Stationary.midpoint]
  rw [hu,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv
    ((he t hp hl.le _ w).trans (mul_le_mul_of_nonneg_right
      (hB.le_tsum w (fun x _ => hb x)) (by positivity))))

end BerryTabor.Canonical.Transport
