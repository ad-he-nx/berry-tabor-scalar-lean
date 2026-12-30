module

public import BerryTabor.ConcentrationJetRule
public import BerryTabor.JetResponse
public import BerryTabor.MovingPhysical
public import BerryTabor.Localization

@[expose] public section


/-!
# Local rules in oriented action cubes

Rescale the semiclassical parameter with the side length. For a symbol
pulled back from physical coordinates this operation agrees exactly with
evaluation of the original rule at the physical action and physical h.
-/

noncomputable section

namespace BerryTabor.Jet.Rule

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Cube (Family)
open Batch (Frame FunctionSpace)

variable {d m : ℕ} (T : Rule d) (F : Frame d) {L : ℝ}

def inFrame (hL : 0 < L) : Rule d where
  R f t x := L * T.R (f ∘ F.locate L) (t*L) (F.chart L x)
  germ := by
    intro f g x h t
    have hc : Tendsto (F.locate L) (𝓝 (F.chart L x)) (𝓝 x) := by
      simpa only [F.locate_chart hL] using (F.locate_smooth L).continuous.tendsto (F.chart L x)
    exact congrArg (L * ·) (T.germ (h.comp_tendsto hc) _)
  family := by
    intro Z E _ _ _ f a b hf ha hb
    have hh : Family (fun z : Z => fun p : E × Point d => f z (p.1,F.locate L p.2)) :=
      hf.comp (Family.constant (contDiff_fst.prodMk ((F.locate_smooth L).comp contDiff_snd)))
    have ht := ha.mul (Family.constant (u := fun _ : E => L) contDiff_const)
    have hx := (Family.constant (F.chart_smooth L)).comp hb
    exact (Family.constant (u := fun _ : E => L) contDiff_const).mul (T.family hh ht hx)

theorem inFrame_symbol (hL : 0 < L) (H : Point d → ℝ) (t : ℝ) :
    (T.inFrame F hL).symbol (H ∘ F.chart L) t =
      T.symbol H (t*L) ∘ F.chart L := by
  have he : (H ∘ F.chart L) ∘ F.locate L = H := by
    funext y
    simp only [Function.comp_apply,F.chart_locate hL]
  funext x
  simp only [symbol,inFrame,he,mul_assoc,Function.comp_apply]

theorem normalized_eq (B : Fin m → Frame d) (hL : 0 < L) (H : Point d → ℝ) :
    Batch.Moving.normalized B L (T.symbol H) =
      fun t i => (T.inFrame (B i) hL).symbol (H ∘ (B i).chart L) t := by
  funext t i
  exact (T.inFrame_symbol (B i) hL H t).symm

theorem symbol_family :
    Family (fun H : FunctionSpace d => Function.uncurry (T.symbol H.val)) := by
  have hh : Family (fun H : FunctionSpace d => H.val) :=
    ⟨fun H => H.smooth,Cube.variation_joint d⟩
  have hg : Family (fun H : FunctionSpace d => fun p : (ℝ × Point d) × Point d => H.val p.2) :=
    hh.comp (Family.constant contDiff_snd)
  have ht := Family.constant (Z := FunctionSpace d) (u := @Prod.fst ℝ (Point d)) contDiff_fst
  have hx := Family.constant (Z := FunctionSpace d) (u := @Prod.snd ℝ (Point d)) contDiff_snd
  exact (hh.comp hx).add (ht.mul (T.family hg ht hx))

theorem measurable_normalized (B : Fin m → Frame d) (L t : ℝ) (i : Fin m) :
    Measurable fun z : FunctionSpace d × Point d =>
      Batch.Moving.normalized B L (T.symbol z.1.val) t i z.2 := by
  have hc : Continuous (fun z : FunctionSpace d × Point d =>
      (z.1,(t*L,(B i).chart L z.2))) :=
    continuous_fst.prodMk (continuous_const.prodMk
      (((B i).chart_smooth L).continuous.comp continuous_snd))
  exact (T.symbol_family.continuous.comp hc).measurable

private lemma unit_dense (d : ℕ) :
    closure (interior (core (0 : Point d) 1)) = core 0 1 := by
  let V := ⋂ i : Fin d, (fun x : Point d => x i) ⁻¹' Ioo (0:ℝ) 1
  have hv : IsOpen V :=
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have he : V ⊆ core (0 : Point d) 1 := by
    intro x hx
    have hh (i : Fin d) : x i ∈ Ioo (0:ℝ) 1 := mem_iInter.mp hx i
    exact ⟨fun i => (hh i).1.le,fun i => by simpa [Rare.Box.shift] using (hh i).2.le⟩
  have hn : (interior (core (0 : Point d) 1)).Nonempty :=
    ⟨fun _ => 1/2,interior_maximal he hv (mem_iInter.mpr fun _ => by
      change 1/2 ∈ Ioo (0:ℝ) 1
      norm_num)⟩
  exact ((show Convex ℝ (core (0 : Point d) 1) from convex_Icc _ _).closure_interior_eq_closure_of_nonempty_interior hn).trans isClosed_Icc.closure_eq

/-- Locality on the closed cube uses continuity to handle the faces. -/
theorem symbol_congr {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g (core 0 1)) (h : ℝ) :
    EqOn (T.symbol f h) (T.symbol g h) (core 0 1) := by
  have hh : EqOn (T.symbol f h) (T.symbol g h) (interior (core 0 1)) := by
    intro x hx
    have hgerm : f =ᶠ[𝓝 x] g :=
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hy => he hy
    rw [symbol,symbol,hgerm.eq_of_nhds,T.germ hgerm]
  rw [← unit_dense d]
  exact hh.closure ((T.symbol_smooth hf).continuous.comp
    (continuous_const.prodMk continuous_id)) ((T.symbol_smooth hg).continuous.comp
    (continuous_const.prodMk continuous_id))

theorem normalized_congr (B : Fin m → Frame d) (hL : 0 < L)
    {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ i, EqOn (f ∘ (B i).chart L) (g ∘ (B i).chart L) (core 0 1))
    (h : ℝ) (i : Fin m) :
    EqOn (Batch.Moving.normalized B L (T.symbol f) h i)
      (Batch.Moving.normalized B L (T.symbol g) h i) (core 0 1) := by
  rw [T.normalized_eq B hL,T.normalized_eq B hL]
  exact (T.inFrame (B i) hL).symbol_congr (hf.comp ((B i).chart_smooth L))
      (hg.comp ((B i).chart_smooth L)) (he i) h

end BerryTabor.Jet.Rule

