module

public import BerryTabor.JetImage
public import BerryTabor.TestExpansion
public import BerryTabor.SamplingMidpoint

@[expose] public section


/-!
# Finite-jet locality of the physical compression

A symbol difference with sufficiently many zero derivatives over the
action x produces small columns at *every* nearby lattice site. The
local sampling theorem then deals with the moving Weyl midpoint.
-/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Canonical Canonical.Transport Canonical.Transport.Test
open Stationary MeasureTheory Set Topology Filter IntegralActions Toroidal UnitAddTorus Symbol
open scoped Distributions ContDiff
open Rare.Box (Label)

variable {d n : ℕ} {R : TopologicalSpace.Compacts (Left.Data d)} {h : ℝ}
variable {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {tube : Set (Space d) → Set X}
    (F : ProductPatch B P S O tube)


local instance jetCompressSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance jetCompressProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Canonical.Division
variable {x : Space d}

def FlatAt (b : Symbols F.count R) (x : Space d) :=
  ∀ i y, (y,x) ∈ (F.atoms i).G.D →
    let T := F.atoms i
    Flat (2*(2*forwardOrder d)) (part i b)
      (0,T.q (T.G.z (y,x)),T.p (T.G.z (y,x)))

theorem tiny {b : Symbols F.count R} (hb : F.FlatAt b x) :
    Sampling.Tiny F.θ x (forwardOrder d) (F.variedPair b) := by
  intro z hz
  let n (h : ℝ) := (integerAction d).symm (z h)
  let I (h : ℝ) := actionPoint F.θ h (n h)
  have he (h : ℝ) : integerAction d (n h) = z h := (integerAction d).apply_symm_apply _
  have hi : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖I h - x‖ ≤ K*h := by
    simpa only [I,actionPoint,he,Sampling.Near] using hz
  have hh (i : Fin F.count) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖(F.varied b i).first F.θ h (mFourierLp 2 (n h))‖ ≤ C*h^forwardOrder d := by
    let T := F.atoms i
    have him : T.C.Image (F.appliedTo b i) (part i b) :=
      (T.C.image (smooth_part i b) (compact_part i b)).choose_spec
    obtain ⟨C,hC,hc⟩ := him.small (smooth_part i b) (compact_part i b) (hb i) hi
    refine ⟨‖T.U.insert‖ * C,by positivity,?_⟩
    filter_upwards [hc,self_mem_nhdsWithin] with h ht (hp : 0 < h)
    rw [Atom.first,ContinuousLinearMap.comp_apply,Window.Column.A,
      operator_column _ _ _ _ _ hp,mul_assoc]
    exact T.U.insert.le_of_opNorm_le_of_le le_rfl ht
  choose C hC hc using hh
  have ha : small 0 F.inputMap :=
    (F.physical.gram.mixed F.input_limited F.input_limited).bound
  have hf : small 0 (fourier F.inputMap) := ha.through_bound (torusUnitary d)
  obtain ⟨D,hD,hd⟩ := hf
  refine ⟨D * ∑ i, C i,mul_nonneg hD (Finset.sum_nonneg fun i _ => hC i),?_⟩
  filter_upwards [hd,eventually_all.mpr hc] with h hl hh'
  rw [pow_zero,mul_one] at hl
  have hm : ‖fourier (F.variedMap b) h (e () (z h))‖ ≤ (∑ i, C i) * h^forwardOrder d := by
    rw [← he h,Polar.fourier_apply,variedMap,Finset.sum_apply,sum_apply,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh' i)
  rw [variedPair,pair,ContinuousLinearMap.comp_apply,mul_assoc]
  exact ContinuousLinearMap.le_of_opNorm_le_of_le _
    (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hl) hm

theorem response_equal {b c : Symbols F.count R} (hb : F.FlatAt (b-c) x)
    {i : ℕ} (hi : i < forwardOrder d) :
    F.response b i () x = F.response c i () x := by
  funext k
  obtain ⟨L,hL⟩ := (F.entries R).coefficient F.response_rep hi x k
  have he := Sampling.detects (F.response_rep (b-c)) (F.tiny hb) i hi k
  rw [← hL,map_sub,hL,hL] at he
  exact sub_eq_zero.mp he

end BerryTabor.Polar.ProductPatch
