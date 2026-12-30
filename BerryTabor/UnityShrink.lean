module

public import BerryTabor.UnityRestrict
public import BerryTabor.SpanFramePhysical

@[expose] public section


/-!
# Restriction of the prescribed lower symbols and the signed mean test

Use positivity of the Schur operator to force every retained diagonal
coefficient to vanish on the original open domain. This is what allows
the signed inequalities to pass to smaller sets.
-/

noncomputable section
namespace BerryTabor.Toroidal.Angular.OpenPrescription
open IntegralActions Set Filter Topology Polar Symbol
open scoped ContDiff

variable {d k : ℕ} {O O' : Set (Space d)} (p : OpenPrescription O k)

def restrict (ho : IsOpen O') (hi : O' ⊆ O) : OpenPrescription O' k where
  opened := ho
  lowerOrder := p.lowerOrder
  smooth i := (p.smooth i).mono (fun _ hx => hi hx)

theorem restrict_germ (ho : IsOpen O') (hi : O' ⊆ O)
    {H H' B B' : Space d → ℝ} (h : EqOn H H' O') (hb : EqOn B B' O')
    {x : Space d} (hx : x ∈ O') (i : ℕ) :
    ∀ᶠ y in 𝓝 x, modes (rawAmplitude p H B i) () y =
      modes (rawAmplitude (p.restrict ho hi) H' B' i) () y := by
  apply mode_germ
  filter_upwards [ho.mem_nhds hx] with y hy
  have he : H =ᶠ[𝓝 y] H' := (ho.eventually_mem hy).mono fun _ hz => h hz
  unfold rawAmplitude
  split <;> dsimp only
  · rw [hb hy]
  · rw [(jet_local d k).germ (H := fun _ => H) (H' := fun _ => H') (j := ()) he]
    rfl

end BerryTabor.Toroidal.Angular.OpenPrescription

namespace BerryTabor.Polar
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O S' O' : Set (Space d)}
    {H H' : Space d → ℝ} {g : OpenPrescription O r} {p : OpenPrescription O k}
    {tube tube' : Set (Space d) → Set X}

namespace PhysicalPatch
variable {F : PhysicalPatch B P S O tube}

theorem Checks.mean_restrict (c : F.Checks H g p) (ho : IsOpen O') (hi : O' ⊆ F.D) :
    DiagonalTest.meanTest O' (forwardOrder d)
      (DiagonalTest.schurJet (forwardOrder d) (order d+d)
        F.gram.symbol F.energy.symbol F.square.symbol) := by
  have hA := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).1)
  have hL := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).2)
  have he := DiagonalTest.schur_zero (F.gram.mixed hA hA).rep (F.energy.mixed hA hL).rep
    (F.square.mixed hL hL).rep F.opened c.mean
  intro i h
  have hz : (fun x => (DiagonalTest.schurJet (forwardOrder d) (order d+d)
      F.gram.symbol F.energy.symbol F.square.symbol i () x 0).re) =ᵐ[volume.restrict O']
      (fun _ => (0:ℝ)) :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx => by simp [he i h x (hi hx)]
  exact ⟨(integrable_zero _ _ _).congr hz.symm, by rw [integral_congr_ae hz,integral_zero]⟩

end PhysicalPatch
end BerryTabor.Polar
