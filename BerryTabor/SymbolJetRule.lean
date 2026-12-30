module

public import BerryTabor.SymbolJetSection
public import BerryTabor.RarePolarAmplitudes

@[expose] public section


/-!
# Finite differential dependence on the Hamiltonian

A rule can be given on smooth Hamiltonians, including Hamiltonians smooth
only on the chart. Smooth dependence on finite dimensional parameter
families and equality on equal jets give an actual open prescription,
without requiring an a priori formula on non-symmetric tensors.
-/
noncomputable section
namespace BerryTabor.Toroidal.Angular
open Filter MeasureTheory Set Topology IntegralActions Symbol
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {H : Space d → ℝ} {x : Space d}

theorem JetSection.extend (ho : IsOpen O) (hx : x ∈ O) (hH : ContDiffOn ℝ ∞ H O) :
    ∃ G : Space d → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] H := by
  obtain ⟨C⟩ := Mask.exists_near (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  refine ⟨fun y => C.ψ y * H y,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : y ∈ tsupport C.ψ
    · exact C.smooth.contDiffAt.mul (hH.contDiffAt (ho.mem_nhds (C.inside h)))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    change C.ψ z = 0 at hz
    simp [hz]
  filter_upwards [C.near x (mem_singleton x)] with y hy
  change C.ψ y = 1 at hy
  rw [hy,one_mul]

theorem JetSection.on_open (ho : IsOpen O) (hx : x ∈ O) (hH : ContDiffOn ℝ ∞ H O) :
    jet k (fun _ => realize (jet k (fun _ => H) () x)) () x = jet k (fun _ => H) () x := by
  obtain ⟨G,hG,hg⟩ := extend ho hx hH
  rw [← (jet_local d k).germ (H := fun _ => G) (H' := fun _ => H) (j := ()) hg]
  exact jet_realize hG x

/-- Only the finitely many strictly lower orders used in the normal
form must be supplied. The parameter space is fixed at the dimension
of the jet space, but there is no assumption of a formula on jets. -/
structure DifferentialRule (O : Set (Space d)) (k : ℕ) where
  opened : IsOpen O
  term : ℕ → (Space d → ℝ) → Space d → Angle d → ℝ
  finite : ∀ i, 0 < i → i < order d → ∀ H G : Space d → ℝ,
    ContDiffOn ℝ ∞ H O → ContDiffOn ℝ ∞ G O → ∀ x ∈ O,
      (∀ j ≤ k, iteratedFDeriv ℝ j H x = iteratedFDeriv ℝ j G x) → term i H x = term i G x
  family : ∀ i, 0 < i → i < order d → ∀ F : Input d k → Space d → ℝ,
    ContDiff ℝ ∞ (fun z : Input d k × Space d => F z.1 z.2) →
    ContDiffOn ℝ ∞ (fun p : Input d k × Rare.Box.Point d =>
      term i (F p.1) p.1.1 (project p.2)) {p | p.1.1 ∈ O}

namespace DifferentialRule
variable (R : DifferentialRule O k)

def prescribe : OpenPrescription O k where
  opened := R.opened
  lowerOrder i := if 0 < i ∧ i < order d then fun v => R.term i (JetSection.realize v) v.1 else 0
  smooth i := by
    split
    · rename_i h
      exact R.family i h.1 h.2 _ JetSection.section_smooth
    exact contDiffOn_const

theorem agrees (hH : ContDiffOn ℝ ∞ H O) (hx : x ∈ O) {i : ℕ}
    (hi : 0 < i) (hi' : i < order d) :
    R.prescribe.lowerOrder i (jet k (fun _ => H) () x) = R.term i H x := by
  simp only [prescribe,ite_eq_left (And.intro hi hi')]
  let v := jet k (fun _ => H) () x
  have hs : ContDiff ℝ ∞ (JetSection.realize v) :=
    JetSection.section_smooth.comp (contDiff_const.prodMk contDiff_id)
  refine R.finite i hi hi' _ H hs.contDiffOn hH x hx ?_
  intro j hj
  exact congrFun (congrArg Prod.snd (JetSection.on_open (k := k) R.opened hx hH)) ⟨j,Nat.lt_succ_of_le hj⟩

end DifferentialRule
end BerryTabor.Toroidal.Angular
