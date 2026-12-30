module

public import BerryTabor.ConcentrationComplete
public import BerryTabor.ConcentrationJetCountable

@[expose] public section


/-!
# Compactifying a proper action Hamiltonian on all energy bands

Choose the integer energy offset and support radius after sampling.
Every test on the compactified symbol already holds on one common
Borel transverse set, with the original support constraint on probes.
-/

noncomputable section

namespace BerryTabor.Compactification

open Filter MeasureTheory Set Topology Probe
open Rare.Box (Point)
open Batch (FunctionSpace)
open scoped ContDiff

variable {d n : ℕ} {ι : Type*} [Countable ι]

def χ (r : ℕ) : ContDiffBump (0 : Point d) :=
  ⟨(r:ℝ)+1/2,(r:ℝ)+1,by positivity,by linarith⟩

def cut (c r : ℕ) (H : FunctionSpace d) : FunctionSpace d :=
  ⟨fun x => χ r x * (H.val x - c),(χ r).contDiff.mul (H.smooth.sub contDiff_const)⟩

theorem cut_compact (c r : ℕ) (H : FunctionSpace d) :
    HasCompactSupport (cut c r H).val :=
  (χ r).hasCompactSupport.mul_right (f' := fun x => H.val x - c)

theorem cut_continuous (d c r : ℕ) : Continuous (cut (d := d) c r) := by
  let g : FunctionSpace d := ⟨χ r,(χ r).contDiff⟩
  let u : FunctionSpace d := ⟨fun _ => c,contDiff_const⟩
  have he : cut c r = fun H => Cube.mul g (H-u) := by
    funext H
    exact Cube.variation_eq (by rw [show (Cube.mul g (H-u)).val =
      fun x => g.val x * (H-u).val x from rfl,Cube.val_sub]; rfl)
  rw [he]
  exact (Cube.mul_continuous g).comp (continuous_id.sub continuous_const)

theorem cut_eq (c r : ℕ) (H : FunctionSpace d) {x : Point d} (hx : x ∈ Metric.ball 0 r) :
    (cut c r H).val x = H.val x - c := by
  have he : x ∈ Metric.closedBall (0 : Point d) (χ (d := d) r).rIn :=
    (Metric.mem_ball.mp hx).le.trans (show (r:ℝ) ≤ r+1/2 by linarith)
  change χ r x * (H.val x - c) = _
  rw [(χ r).one_of_mem_closedBall he,one_mul]

theorem cut_nonneg {c r : ℕ} {H : FunctionSpace d} {x : Point d}
    (h : H.val ⁻¹' Iic c ⊆ Metric.ball 0 r) (hx : x ∉ Metric.ball 0 r) :
    0 ≤ (cut c r H).val x :=
  mul_nonneg (χ r).nonneg (sub_nonneg.mpr (lt_of_not_ge (mt (@h x) hx)).le)

theorem exists_cover (H : FunctionSpace d)
    (hH : ∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) (b : ℝ)
    {A : Set (Point d)} (hA : Bornology.IsBounded A) :
    ∃ c r : ℕ, b < c ∧ H.val ⁻¹' Iic c ⊆ Metric.ball 0 r ∧ A ⊆ Metric.ball 0 r := by
  obtain ⟨c,hc⟩ := exists_nat_gt b
  obtain ⟨R,hR⟩ := ((hH c).union hA).subset_ball 0
  obtain ⟨r,hr⟩ := exists_nat_gt R
  exact ⟨c,r,hc,subset_union_left.trans (hR.trans (Metric.ball_subset_ball hr.le)),
    subset_union_right.trans (hR.trans (Metric.ball_subset_ball hr.le))⟩

theorem cut_add {W : Set (Point d)} {r : ℕ} (c : ℕ) (H v : FunctionSpace d)
    (hv : v ∈ Cube.supported (W ∩ Metric.ball 0 r)) :
    cut c r (Cube.translate H v) = Cube.translate (cut c r H) v := by
  apply Cube.variation_eq
  funext x
  change _ = (cut c r H).val x + v.val x
  by_cases hx : x ∈ Metric.ball 0 r
  · rw [cut_eq _ _ _ hx,cut_eq _ _ _ hx]
    change H.val x + v.val x - c = _
    ring
  change χ r x * (H.val x + v.val x - c) = χ r x * (H.val x - c) + v.val x
  rw [hv x (fun h => hx h.2),add_zero,add_zero]

theorem pullback {W : Set (Point d)} {P : FunctionSpace d → Prop} (c r : ℕ)
    (hp : Prevalent (Cube.shiftOn (W ∩ Metric.ball 0 r)) P) :
    Prevalent (Cube.shiftOn W) (fun H => P (cut c r H)) := by
  obtain ⟨Q,hQ,hp⟩ := Cube.supported_borel hp
  suffices hh : Cube.Transverse W (fun H => Q (cut c r H)) by
    obtain ⟨S,hS,he,hk⟩ := hh.prevalent
    exact ⟨S,hS,fun H hH => hp _ (he H hH),hk⟩
  refine ⟨(cut_continuous d c r).measurable hQ.measurable,fun U hU => ?_⟩
  obtain ⟨ν,K,hK,hk,ha,hg⟩ := hQ.probe U hU
  refine ⟨ν,K,hK,?_,ha,?_⟩
  · exact fun _ h => ⟨(hk h).1,fun x hx => (hk h).2 x (fun hm => hx hm.1)⟩
  intro H
  filter_upwards [ha,hg (cut c r H)] with v hv h
  rwa [cut_add c H v (hk hv).2]

theorem prepared {W : Set (Point (n+2))} (R : ι → Jet.Rule (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H => ∀ c r : ℕ,
      (∀ᵐ x ∂volume.restrict (W ∩ Metric.ball 0 r), Jets.Regular (cut c r H).val x) ∧
        ∀ q, Batch.Moving.On (W ∩ Metric.ball 0 r) ((R q).symbol (cut c r H).val)) := by
  apply Cube.supported_all
  intro c
  apply Cube.supported_all
  intro r
  exact pullback c r (Jet.supported_countable R (hW.inter Metric.isOpen_ball))

end BerryTabor.Compactification

