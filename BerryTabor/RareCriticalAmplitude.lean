module

public import BerryTabor.RareCriticalGain
public import BerryTabor.RareCriticalSubmersion

@[expose] public section


/-!
# Compactly supported amplitudes on an open phase domain

The support condition is uniform in h. A smooth localization can be
split off before each local calculation. Reduction is stable under
the resulting finite sums.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (Variables osc)

variable {m n : ℕ} {a b : Param n m → ℂ} {φ : Base n m → ℝ} {O : Set (Base n m)}

structure Smooth (O : Set (Base n m)) (a : Param n m → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : ∃ K ⊆ O, IsCompact K ∧ ∀ p, p.2 ∉ K → a p = 0

def ZeroOnCritical (φ : Base n m → ℝ) (a : Param n m → ℂ) : Prop :=
  ∀ x, gradient φ x = 0 → a (0,x) = 0

def localize (χ : Base n m → ℝ) (a : Param n m → ℂ) (p : Param n m) := χ p.2 • a p

def phaseIntegral (φ : Base n m → ℝ) (a : Param n m → ℂ) (h : ℝ) (x : Variables n) : ℂ :=
  osc volume (fun y => φ (x,y)) (slice a h x) h

def Reduced (O : Set (Base n m)) (φ : Base n m → ℝ) (a : Param n m → ℂ) : Prop :=
  ∃ b, Smooth O b ∧ ∀ h : ℝ, 0 < h → ∀ x, phaseIntegral φ a h x = h * phaseIntegral φ b h x

theorem Smooth.zero : Smooth O (0 : Param n m → ℂ) :=
  ⟨contDiff_const,∅,empty_subset _,isCompact_empty,fun _ _ => rfl⟩

theorem Smooth.add (ha : Smooth O a) (hb : Smooth O b) : Smooth O (a+b) := by
  obtain ⟨K,hK,hc,h⟩ := ha.compact
  obtain ⟨L,hL,hc',h'⟩ := hb.compact
  refine ⟨ha.smooth.add hb.smooth,K ∪ L,union_subset hK hL,hc.union hc',?_⟩
  intro p hp
  rw [Pi.add_apply,h p (fun h => hp (.inl h)),h' p (fun h => hp (.inr h)),add_zero]

theorem Smooth.localize (ha : Smooth O a) {χ : Base n m → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Smooth O (localize χ a) := by
  obtain ⟨K,hK,hc,h⟩ := ha.compact
  refine ⟨(hχ.comp contDiff_snd).smul ha.smooth,K,hK,hc,?_⟩
  intro p hp
  rw [Critical.localize,h p hp,smul_zero]

theorem ZeroOnCritical.localize (ha : ZeroOnCritical φ a) (χ : Base n m → ℝ) :
    ZeroOnCritical φ (localize χ a) := by
  intro x hx
  rw [Critical.localize,ha x hx,smul_zero]

theorem Smooth.slice_smooth (ha : Smooth O a) (h : ℝ) (x : Variables n) :
    ContDiff ℝ ∞ (slice a h x) :=
  ha.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem Smooth.slice_compact (ha : Smooth O a) (h : ℝ) (x : Variables n) :
    HasCompactSupport (slice a h x) := by
  obtain ⟨K,_,hc,hk⟩ := ha.compact
  exact HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd) fun y hy =>
    ⟨(x,y),by_contra (fun hn => hy (hk (h,x,y) hn)),rfl⟩

theorem Smooth.transverse (ha : Smooth O a) (i : Fin m) : Smooth O (transverse i a) := by
  obtain ⟨K,hK,hc,h⟩ := ha.compact
  refine ⟨(ha.smooth.fderiv_right (by simp)).clm_apply contDiff_const,K,hK,hc,?_⟩
  intro p hp
  have he : a =ᶠ[𝓝 p] 0 := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hc.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    exact h q hq
  rw [Critical.transverse,he.fderiv_eq]
  simp

theorem integral_add (hφ : ContDiff ℝ ∞ φ) (ha : Smooth O a) (hb : Smooth O b)
    (h : ℝ) (x : Variables n) :
    phaseIntegral φ (a+b) h x = phaseIntegral φ a h x + phaseIntegral φ b h x := by
  have hp : ContDiff ℝ ∞ (fun y => φ (x,y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have he := MeasureTheory.integral_add
    (Nonstationary.integrable (μ := volume) hp (ha.slice_smooth h x) (ha.slice_compact h x) h)
    (Nonstationary.integrable hp (hb.slice_smooth h x) (hb.slice_compact h x) h)
  simpa only [phaseIntegral,slice,osc,Pi.add_apply,add_mul] using he

theorem Reduced.add (hφ : ContDiff ℝ ∞ φ) (ha : Smooth O a) (hb : Smooth O b)
    (ha' : Reduced O φ a) (hb' : Reduced O φ b) : Reduced O φ (a+b) := by
  obtain ⟨u,hu,he⟩ := ha'
  obtain ⟨v,hv,hf⟩ := hb'
  refine ⟨u+v,hu.add hv,fun h hh x => ?_⟩
  rw [integral_add hφ ha hb,integral_add hφ hu hv,he h hh,hf h hh,mul_add]

theorem Reduced.zero : Reduced O φ (0 : Param n m → ℂ) := by
  refine ⟨0,Smooth.zero,fun h _ x => ?_⟩
  simp [phaseIntegral,osc,slice]

theorem localize_sum (χ : Base n m → ℝ) (a : Param n m → ℂ) :
    a = localize χ a + localize (1-χ) a := by
  funext p
  simp only [Pi.add_apply,localize,Pi.sub_apply,Pi.one_apply,sub_smul,one_smul]
  abel

end BerryTabor.Critical
