module

public import BerryTabor.TransverseRegular
public import BerryTabor.PhaseBridgeShift

@[expose] public section


/-! # The common critical section in nonlinear coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {F : V → V}
    (G : Generator q p a t) (H : Generator Q P a s)

structure Change (q p Q P : V × V → V) (a : V × V) (F : V → V) : Prop where
  smooth : ContDiff ℝ ∞ F
  regular : ∀ᶠ r in 𝓝 a, Function.Injective (fderiv ℝ F (q r))
  lifted : ∀ᶠ r in 𝓝 a, Related q p Q P F r

def center (q Q P : V × V → V) (s : ℝ) (r : V × V) := (q r,Q r + s • P r)

def transverse (F : V → V) (S : V × V → ℝ) (s t : ℝ) (u : V × V) :=
  jointPhase F S s t u.1 u.2

include H in
theorem section_smooth :
    ∀ᶠ u in 𝓝 (project q p t a), ContDiffAt ℝ ∞ (center q Q P s ∘ G.z) u := by
  have hc := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hc
  have hp := H.target.self_of_nhds.1.2.1
  rw [H.source.self_of_nhds] at hp
  have he := ((hp.derivative s).continuousAt.tendsto.comp hc).eventually H.target
  filter_upwards [G.target,hc.eventually H.source,he] with u hu hz hw
  have h := hw.1.2.1
  rw [Function.comp_apply,hz] at h
  exact (hu.1.2.1.1.comp u hu.1.1).prodMk
    ((h.1.add (h.2.1.const_smul s)).comp u hu.1.1)

theorem critical_section [FiniteDimensional ℝ V] (hf : Change q p Q P a F)
    (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ u in 𝓝 (project q p t a),
      fderiv ℝ (transverse F H.S s t u) (center q Q P s (G.z u)) = 0 ∧
      ∃ D : (V × V) ≃L[ℝ] ((V × V) →L[ℝ] ℝ), D.toContinuousLinearMap = (1/2 : ℝ) •
        fderiv ℝ (fderiv ℝ (transverse F H.S s t u)) (center q Q P s (G.z u)) := by
  have hc := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hc
  have hp := H.target.self_of_nhds.1.2.1
  rw [H.source.self_of_nhds] at hp
  have he := ((hp.derivative s).continuousAt.tendsto.comp hc).eventually
    (eventually_eventually_nhds.mpr H.target)
  filter_upwards [G.target,hc.eventually H.source,he,hc.eventually hf.regular,
    hc.eventually (eventually_eventually_nhds.mpr hf.lifted)] with u hu hz hw hi hr
  have hj : (G.z u).2 = u.2 := (congrArg Prod.snd hu.1.2.2.1 : (project q p t (G.z u)).2 = _)
  let w := (center q Q P s (G.z u)).2
  have heq : (w,u.2) = project Q P s (G.z u) := Prod.ext rfl hj.symm
  rw [Function.comp_apply] at hw
  rw [← heq] at hw hz
  have ht := joint_regular hf.smooth hs H.pos.ne' G.pos.ne' hw hu.1 hz
    (by rw [hz]; exact hr) (by rw [hz]; exact hi)
  rw [hz] at ht
  exact ht

theorem family_smooth {S : V × V → ℝ} (hf : ContDiff ℝ ∞ F)
    (hs : ContDiff ℝ ∞ S) (s t : ℝ) :
    ContDiff ℝ ∞ (fun x : (V × V) × (V × V) => transverse F S s t x.1 x.2) := by
  apply ContDiff.add
  · exact (moved_smooth hf hs s).comp
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst.snd))
  · exact contDiff_const.mul ((contDiff_fst.fst.sub contDiff_snd.fst).inner ℝ
      (contDiff_fst.fst.sub contDiff_snd.fst))

end BerryTabor.Canonical.Transport
