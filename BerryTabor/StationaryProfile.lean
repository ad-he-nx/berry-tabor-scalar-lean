module

public import BerryTabor.StationarySlopes

@[expose] public section


/-! # Compact control of arbitrary directional derivatives of the amplitude -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]

structure Profile (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (m : ℕ)
    extends Family (P × P) m where
  L : Set P
  bound : IsCompact L
  active : ∀ p d x, p ∉ L → a ((p,d),x) = 0

namespace Profile
variable (A : Profile P m)

def start {b : P × E m → ℂ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    Profile P m where
  a y := b (y.1.1,y.2)
  smooth := hb.comp (by fun_prop)
  K := Prod.snd '' tsupport b
  compact := hk.image continuous_snd
  support p x h := image_eq_zero_of_notMem_tsupport fun hx => h ⟨(p.1,x),hx,rfl⟩
  L := Prod.fst '' tsupport b
  bound := hk.image continuous_fst
  active p d x h := image_eq_zero_of_notMem_tsupport fun hx => h ⟨(p,x),hx,rfl⟩

def step : Profile P m where
  a y := fderiv ℝ A.a y ((y.1.2,0),0)
  smooth := (A.smooth.fderiv_right (by simp)).clm_apply (by fun_prop)
  K := A.K
  compact := A.compact
  support p x hx := (A.variation (p.2,0)).support p x hx
  L := A.L
  bound := A.bound
  active p d x h := by
    have he : A.a =ᶠ[𝓝 ((p,d),x)] 0 := by
      filter_upwards [continuous_fst.fst.continuousAt.preimage_mem_nhds
        (A.bound.isClosed.isOpen_compl.mem_nhds h)] with u hu
      exact A.active _ _ _ hu
    rw [he.fderiv_eq]
    simp

theorem compact_range (R : ℝ) :
    ∃ S : Set (Amp m), IsCompact S ∧ ∀ p d : P, ‖d‖ ≤ R → A.bundle (p,d) ∈ S := by
  let D := A.L ×ˢ Metric.closedBall (0:P) R
  have hc : IsCompact D := A.bound.prod (isCompact_closedBall _ _)
  refine ⟨insert 0 (A.bundle '' D),(hc.image A.continuous).insert _,?_⟩
  intro p d hd
  by_cases hp : p ∈ A.L
  · exact Or.inr ⟨(p,d),⟨hp,by simpa using hd⟩,rfl⟩
  left
  ext x
  exact A.active p d x hp

end Profile
end BerryTabor.Stationary
