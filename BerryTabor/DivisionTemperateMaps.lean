module

public import BerryTabor.DivisionTemperateIntegral

@[expose] public section


/-! # The plane-wave character and translated symbol have polynomial growth -/
noncomputable section
namespace BerryTabor.Canonical.Division.Temp
open Stationary MeasureTheory Set Topology Filter Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V F : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : V × E d → F}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem pair {a : V → F} {b : V → W} (ha : HasTemperateGrowth a)
    (hb : HasTemperateGrowth b) : HasTemperateGrowth (fun x => (a x,b x)) := by
  have hh := ((ContinuousLinearMap.inl ℝ F W).hasTemperateGrowth.comp ha).add
    ((ContinuousLinearMap.inr ℝ F W).hasTemperateGrowth.comp hb)
  simpa only [Pi.add_def,comp_def,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add] using hh

theorem fst {a : V → F × W} (ha : HasTemperateGrowth a) :
    HasTemperateGrowth (fun x => (a x).1) :=
  (ContinuousLinearMap.fst ℝ F W).hasTemperateGrowth.comp ha

theorem snd {a : V → F × W} (ha : HasTemperateGrowth a) :
    HasTemperateGrowth (fun x => (a x).2) :=
  (ContinuousLinearMap.snd ℝ F W).hasTemperateGrowth.comp ha

theorem osc_formula (x y : E d) :
    Bilinear.oscillation 1 ⟪x,y⟫ =
      Complex.exp (((2 * Real.pi * ⟪x,y⟫ : ℝ) : ℂ) * Complex.I) := by
  unfold Bilinear.oscillation
  congr 1
  push_cast
  ring

theorem osc {x y : V → E d} (hx : HasTemperateGrowth x) (hy : HasTemperateGrowth y) :
    HasTemperateGrowth (fun p => Bilinear.oscillation 1 ⟪x p,y p⟫) := by
  simp only [osc_formula]
  have hi : HasTemperateGrowth (fun p => ⟪x p,y p⟫) :=
    (show E d →L[ℝ] E d →L[ℝ] ℝ from innerSL ℝ).bilinear_hasTemperateGrowth hx hy
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((HasTemperateGrowth.const (2 * Real.pi)).mul hi)

def translate (z : Left.Data d × E d) : Left.Data d :=
  (z.1.1,z.1.2.1,z.1.2.2 + z.1.1 • z.2)

theorem translated : HasTemperateGrowth (translate (d := d)) := by
  have h : HasTemperateGrowth (id : Left.Data d × E d → Left.Data d × E d) := .id
  have t := fst (fst h)
  have x := fst (snd (fst h))
  have p := snd (snd (fst h))
  exact pair t (pair x (p.add (t.smul (snd h))))

def raw (a : Left.Data d → ℂ) (z : Left.Data d × E d) :=
  a (translate z) * Bilinear.oscillation 1 ⟪z.1.2.1,z.2⟫

theorem growth_raw {a : Left.Data d → ℂ} (ha : HasTemperateGrowth a) :
    HasTemperateGrowth (raw a) := by
  have h : HasTemperateGrowth (id : Left.Data d × E d → Left.Data d × E d) := .id
  exact (ha.comp translated).mul (osc (fst (snd (fst h))) (snd h))

theorem growth_family {a : V × Left.Data d → ℂ} (ha : HasTemperateGrowth a) :
    HasTemperateGrowth (fun z : (V × Left.Data d) × E d => raw (fun y => a (z.1.1,y)) (z.1.2,z.2)) := by
  have h : HasTemperateGrowth (id : (V × Left.Data d) × E d → (V × Left.Data d) × E d) := .id
  have w := snd (fst h)
  have he := osc (fst (snd w)) (snd h)
  exact (ha.comp (pair (fst (fst h)) (translated.comp (pair w (snd h))))).mul he

end BerryTabor.Canonical.Division.Temp
