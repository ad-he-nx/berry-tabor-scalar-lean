module

public import BerryTabor.ChangeDensityTerm

@[expose] public section


/-! # Reading the common source in the data of a mixed overlap -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Overlap
open Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ} (U : Overlap d)

def readSource (u : Data d) : E d × E d :=
  U.G.z (project U.q U.p U.t U.a + u.1.1)

theorem readSource_at (x : E d × E d) :
    U.readSource (U.diagonalInput x) = U.G.z (project U.q U.p U.t x) :=
  congrArg U.G.z (first_diag _ _)

theorem readSource_base : U.readSource U.base = U.a := by
  change U.G.z (project U.q U.p U.t U.a + 0) = U.a
  rw [add_zero,U.G.source.self_of_nhds]

theorem readSource_smooth : ∀ᶠ u in 𝓝 U.base, ContDiffAt ℝ ∞ U.readSource u := by
  let Y (u : Data d) := project U.q U.p U.t U.a + u.1.1
  have hd : ContDiff ℝ ∞ Y := contDiff_const.add contDiff_fst.fst
  have ht := hd.continuous.tendsto U.base
  rw [show Y U.base = project U.q U.p U.t U.a from add_zero _] at ht
  filter_upwards [ht.eventually U.G.target] with u hu
  exact hu.1.1.comp u hd.contDiffAt

theorem readSource_tendsto : Tendsto U.readSource (𝓝 U.base) (𝓝 U.a) := by
  have hp := U.readSource_smooth.self_of_nhds.continuousAt.tendsto
  rwa [U.readSource_base] at hp

theorem data_tendsto : Tendsto U.diagonalInput (𝓝 U.a) (𝓝 U.base) := by
  let y := project U.q U.p U.t U.a
  have hi := (show Continuous (diagIndex y) by unfold diagIndex index; fun_prop).tendsto y
  rw [show diagIndex y y = 0 by simp [diagIndex,index]] at hi
  have hL := Inertia.canonical U.G
  have hR := Inertia.canonical U.H
  have ht := (hL.derivative U.t).continuousAt.tendsto
  have hc : ContinuousAt (center U.q U.Q U.P U.s) U.a :=
    hL.1.continuousAt.prodMk_nhds
      (hR.1.continuousAt.add (hR.2.1.continuousAt.const_smul U.s))
  exact (hi.comp ht).prodMk_nhds hc.tendsto

end BerryTabor.Canonical.Transport.Overlap
