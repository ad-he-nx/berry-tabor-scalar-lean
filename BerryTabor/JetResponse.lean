module

public import BerryTabor.JetBase
public import BerryTabor.ConcentrationUnitBorel

@[expose] public section


/-! # Continuity and smoothness of symbols and affine coefficients -/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open Cube (Family)

variable {d : ℕ} {Z E F : Type} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fixed {g : Z → F} (hg : Continuous g) :
    Family (fun z (_ : E) => g z) := by
  refine ⟨fun _ => contDiff_const, (Cube.joint_of_smooth
    (f := fun z : F => fun _ : E => z) contDiff_fst).reparam hg⟩

lemma product {f g : Z → E → ℝ} (hf : Family f) (hg : Family g) :
    Family (fun z x => f z x * g z x) :=
  (Family.constant (u := fun y : ℝ × ℝ => y.1 * y.2)
    (contDiff_fst.mul contDiff_snd)).comp (hf.prodMk hg)

variable (T : Rule d) {H : Point d → ℝ} (N : ℕ)

lemma proposed_family (hs : ContDiff ℝ ∞ H) : Family (Cube.proposed H N) :=
  ⟨Cube.smooth H N hs, Cube.joint H N hs⟩

lemma Rule.symbol_smooth (hs : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (Function.uncurry (T.symbol H)) := by
  have hf : ContDiff ℝ ∞ (fun z : ℝ × Point d => T.R H z.1 z.2) :=
    (T.family (Z := Unit) (E := ℝ × Point d)
      (Family.constant (hs.comp contDiff_snd)) (Family.constant contDiff_fst)
      (Family.constant contDiff_snd)).smooth ()
  exact (hs.comp contDiff_snd).add (contDiff_fst.mul hf)

@[simp] lemma Rule.symbol_zero : T.symbol H 0 = H := by
  funext x
  simp [Rule.symbol]


lemma adjusted_family (hs : ContDiff ℝ ∞ H) : Family (adjusted T H N) := by
  let Z := Cube.Varying.State d
  have hp : Family (fun z : Z => Cube.proposed H N z.1) :=
    (proposed_family N hs).reparam continuous_fst
  have hf : Family (fun z : Z => fun y : Point d × Point d => Cube.proposed H N z.1 y.2) :=
    hp.comp (Family.constant contDiff_snd)
  have ht : Family (fun z : Z => fun _ : Point d => z.2.val) :=
    fixed (continuous_subtype_val.comp continuous_snd)
  exact hp.add (product ht (T.family hf ht (Family.constant contDiff_id)))

lemma response_family (hs : ContDiff ℝ ∞ H)
    {ξ : Z → Draw d} {t A : Z → ℝ} {c : Z → Point d}
    (hξ : Continuous ξ) (ht : Continuous t) (ha : Continuous A) (hc : Continuous c) :
    Family (fun z => response T H N (ξ z) (t z) (A z) (c z)) := by
  let P := Params d × Point d
  let g := fun z : (ℝ × Point d) × P => z.1.1 * affine z.1.2 z.2.1.2 z.2.2
  have hg : ContDiff ℝ ∞ g := by
    unfold g P Params affine
    fun_prop
  have hp : Family (fun z => fun y : P => Cube.proposed H N (ξ z) y.2) :=
    ((proposed_family N hs).reparam hξ).comp (Family.constant contDiff_snd)
  have hq : Family (fun z => fun y : P => A z * affine (c z) y.1.2 y.2) :=
    (Family.constant hg).comp ((fixed (ha.prodMk hc)).prodMk (Family.constant contDiff_id))
  exact T.family (hp.add hq) (fixed ht) (Family.constant contDiff_fst)

end BerryTabor.Jet

