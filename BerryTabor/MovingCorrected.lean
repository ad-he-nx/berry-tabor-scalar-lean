module

public import BerryTabor.MovingBorel
public import BerryTabor.MovingPhysical
public import BerryTabor.BatchSupported

@[expose] public section


/-! # A fixed smooth lower-order correction in physical coordinates

The correction is fixed before sampling. The random variation is independent
of h. The allowed correction includes every finite expansion in positive
integer powers of h with fixed smooth action-dependent coefficients.
-/
noncomputable section
namespace BerryTabor.Batch.Moving
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)

structure Correction (d : ℕ) where
  val : ℝ → Point d → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry val)
  vanish : val 0 = 0

variable {m d n : ℕ}

namespace Correction
variable (C : Correction d)

def symbol (H : FunctionSpace d) (h : ℝ) (x : Point d) := H.val x + C.val h x

@[simp] lemma zero (H : FunctionSpace d) : C.symbol H 0 = H.val := by
  ext x
  simp [symbol,C.vanish]

lemma symbol_smooth (H : FunctionSpace d) : ContDiff ℝ ∞ (Function.uncurry (C.symbol H)) :=
  (H.smooth.comp contDiff_snd).add C.smooth

def restrictTo (F : Fin m → Frame d) (L : ℝ) (H : FunctionSpace d) :=
  normalized F L (C.symbol H)

lemma restrict_smooth (F : Fin m → Frame d) (L : ℝ) (H : FunctionSpace d) :
    Smooth (C.restrictTo F L H) := normalized_smooth F (C.symbol_smooth H)

lemma restrict_zero (F : Fin m → Frame d) (L : ℝ) (H : FunctionSpace d) (k) :
    C.restrictTo F L H 0 k = H.val ∘ (F k).chart L := by
  rw [restrictTo,normalized,zero_mul,zero]


lemma restrict_measurable (F : Fin m → Frame d) (L t : ℝ) (i : Fin m) :
    Measurable fun z : FunctionSpace d × Point d => C.restrictTo F L z.1 t i z.2 := by
  have hc : Continuous (fun z : FunctionSpace d × Point d =>
      (z.1,(F i).chart L z.2)) :=
    continuous_fst.prodMk (((F i).chart_smooth L).continuous.comp continuous_snd)
  have he : Continuous (fun z : FunctionSpace d × Point d => (t*L,(F i).chart L z.2)) :=
    continuous_const.prodMk (((F i).chart_smooth L).continuous.comp continuous_snd)
  exact (((Cube.variation_joint _).continuous.comp hc).add
    (C.smooth.continuous.comp he)).measurable

end Correction

variable (C : Correction (n+2)) (F : Fin m → Frame (n+2)) {L : ℝ}

theorem measurable_property (L : ℝ) :
    MeasurableSet {H | Simultaneous (C.restrictTo F L H)} := by
  apply measurable_event (C.restrict_measurable F L) (C.restrict_smooth F L)
  simp_rw [C.restrict_zero]
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    ((F k).pull_continuous L).measurable (Cube.increasing_open _).measurableSet

theorem extended_ae (hL : 0 < L) (c : Fin m → FunctionSpace (n+2))
    (hc : ∀ i j x, x ∈ core (F j).lo L → (c i).val x = if i = j then 1 else 0)
    (N : ℕ) (H : FunctionSpace (n+2)) :
    ∀ᵐ ξ ∂law m (n+2),
      Simultaneous (C.restrictTo F L (Cube.translate H (extend F L c (perturb N ξ)))) := by
  let T := C.restrictTo F L H
  have hs : Smooth T := C.restrict_smooth F L H
  filter_upwards [rational_ae T N hs] with ξ hξ
  let v := perturb N ξ
  let G := Cube.translate H (extend F L c v)
  apply hξ.congr (smooth hs _ _) (C.restrict_smooth F L G)
  intro t i x hx
  let y := (F i).chart L x
  change H.val y + C.val (t*L) y + (v i).val x =
    H.val y + (extend F L c v).val y + C.val (t*L) y
  rw [extend_identity F hL hc v i hx,add_right_comm]


theorem prevalent (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) :
    Prevalent Cube.translate (fun H => Simultaneous (C.restrictTo F L H)) := by
  refine ⟨_,measurable_property C F L, fun _ h => h, ?_⟩
  intro U hU
  obtain ⟨c,hc⟩ := separate F hd
  have he := extend_continuous F L c
  have hu : extend F L c ⁻¹' U ∈ 𝓝 0 := he.continuousAt.preimage_mem_nhds
    (by rw [extend_zero]; exact hU)
  obtain ⟨N,hN⟩ := perturb_small hu
  let f := extend F L c ∘ (perturb (m := m) (d := n+2) N)
  have hf : Continuous f := he.comp (perturb_continuous _ _ _)
  have hk := isCompact_range hf
  let P : ProbabilityMeasure (Ω m (n+2)) := ⟨law _ _,inferInstance⟩
  refine ⟨P.map f,range f,hk,?_,?_,?_⟩
  · rintro _ ⟨ξ,rfl⟩
    exact hN (mem_range_self ξ)
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hk.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro H
  change ∀ᵐ v ∂(P.map f : Measure (FunctionSpace (n+2))), Simultaneous (C.restrictTo F L (Cube.translate H v))
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | Simultaneous (C.restrictTo F L (Cube.translate H v))}
      from (Cube.translate_continuous H).measurable (measurable_property C F L))]
  exact extended_ae C F hL c hc N H

end BerryTabor.Batch.Moving
