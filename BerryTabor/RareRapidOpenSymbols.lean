module

public import BerryTabor.RareRapidClassicalEgorov

@[expose] public section


/-!
# Real angular symbols defined only on a chart

The prescription is smooth over the chart's open action domain. No
smoothness at its boundary or away from it is used. On any compact
subset, multiply by a smooth cutoff in the action argument before
evaluating the jet. This supplies a globally smooth prescription with
the same Fourier germs on that subset.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.Angular

open Symbol IntegralActions

variable {d k : ℕ} {S O : Set (Space d)}

structure Mask (S O : Set (Space d)) where
  ψ : Space d → ℝ
  smooth : ContDiff ℝ ∞ ψ
  inside : tsupport ψ ⊆ O
  near : ∀ x ∈ S, ψ =ᶠ[𝓝 x] 1

theorem Mask.exists_near (hs : IsCompact S) (ho : IsOpen O) (hin : S ⊆ O) :
    Nonempty (Mask S O) := by
  obtain ⟨ψ,hψ,_,hi,he⟩ := RapidModes.smooth_smaller hs (U := O)
    (fun _ hx => ho.mem_nhds (hin hx))
  exact ⟨ψ,hψ,hi,he⟩

structure OpenPrescription (O : Set (Space d)) (k : ℕ) where
  opened : IsOpen O
  lowerOrder : ℕ → Input d k → Angle d → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞
    (fun p : Input d k × Rare.Box.Point d => lowerOrder i p.1 (project p.2))
    {p | p.1.1 ∈ O}

namespace OpenPrescription

variable (p : OpenPrescription O k) (C : Mask S O)

def localize : Prescription d k where
  lowerOrder i v t := C.ψ v.1 * p.lowerOrder i v t
  smooth i := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hc : Continuous (fun r : Input d k × Rare.Box.Point d => r.1.1) :=
      continuous_fst.fst
    by_cases h : x.1.1 ∈ tsupport C.ψ
    · have ht := (p.smooth i).contDiffAt ((p.opened.preimage hc).mem_nhds (C.inside h))
      exact (C.smooth.comp (contDiff_fst.comp contDiff_fst)).contDiffAt.mul ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)]
        with y hy
      change C.ψ y.1.1 = 0 at hy
      simp [hy]

def raw (H : Space d → ℝ) (i : ℕ) : Modes Unit (Space d) (lattice d) :=
  if i = 0 then Symbol.principal (fun _ => H) (lattice d)
    else modes (fun x => p.lowerOrder i (jet k (fun _ => H) () x))

theorem germ {H H' : Space d → ℝ} {x} (hx : x ∈ S) (he : H =ᶠ[𝓝 x] H')
    (i : ℕ) (hi : i < order d) :
    RapidModes.AgreeAt () () x (p.raw H i)
      (((p.localize C).recipe.physical (order d)).val (fun _ => H') i) := by
  unfold RapidModes.AgreeAt
  by_cases h : i = 0
  · subst i
    rw [RapidModes.Formal.physical_first]
    filter_upwards [he] with y hy
    funext l
    simp [raw,Symbol.principal,hy]
  simp only [raw,ite_eq_right h,RapidModes.Formal.physical,ite_eq_left hi,
    RapidModes.hermitian_eq ((p.localize C).hermitian _ _)]
  filter_upwards [C.near x hx,eventually_eventually_nhds.mpr he] with y hy hz
  change C.ψ y = 1 at hy
  have he' : (p.localize C).lowerOrder i (jet k (fun _ => H') () y) =
      p.lowerOrder i (jet k (fun _ => H) () y) := by
    funext t
    rw [(jet_local d k).germ (H := fun _ => H') (H' := fun _ => H) (j := ()) (EventuallyEq.symm hz)]
    change C.ψ y * _ = _
    rw [hy,one_mul]
  funext l
  rw [modes_apply,← he']
  rfl

end OpenPrescription
end BerryTabor.Toroidal.Angular
