module

public import BerryTabor.CalibrationPair
public import BerryTabor.ChangeDensityNormalized

@[expose] public section


/-!
# The product of the actual two half-densities

The left amplitude is evaluated at the left action, the right at the
right action. The square root of the physical Jacobian is evaluated at
the physical integration variable. On the diagonal this gives exactly
the factor inverse to the stationary and angular Jacobians.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations.Pair
open Set Filter Topology Stationary Maslov Maslov.Geometry Transport Transport.Inertia
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} {C : Configurations D J}
    {c : C.Choice} {S : C.Primitive} {i j : J} {a b : Cover D} {t s : ℝ}
    {L : Piece c S i a t} {R : Piece c S j b s} (T : Pair L R)

def density (u : Data d) : ℝ :=
  let v := restoreInput (project (C.q i) (C.p i) t T.x.val) u.1
  Real.sqrt |(fderiv ℝ T.F u.2.1).det| * L.half (v.2.1,v.2.2.1) * R.half (u.2.2,v.2.2.2)

theorem density_smooth : ∀ᶠ u in 𝓝 T.overlap.base, ContDiffAt ℝ ∞ T.density u := by
  have hc : Continuous (fun x => (fderiv ℝ T.F x).det) :=
    (Morse.det_smooth.comp (T.change.smooth.fderiv_right (m := ∞) (by simp))).continuous
  have hn := invertible_det T.change.regular.self_of_nhds
  have he : (fderiv ℝ T.F T.overlap.base.2.1).det ≠ 0 := hn
  filter_upwards [(hc.comp continuous_snd.fst).continuousAt.eventually_ne he] with u hu
  have h₀ : (fderiv ℝ T.F u.2.1).det ≠ 0 := hu
  have hd := ((Morse.det_smooth.comp (T.change.smooth.fderiv_right (m := ∞)
    (by simp))).contDiffAt.abs h₀).sqrt (abs_ne_zero.mpr h₀)
  apply (ContDiffAt.mul (ContDiffAt.mul (hd.comp u contDiffAt_snd.fst) _ ) _)
  · apply L.smooth.contDiffAt.comp
    unfold restoreInput
    fun_prop
  · apply R.smooth.contDiffAt.comp
    unfold restoreInput
    fun_prop

theorem on_diagonal (y : E d × E d) :
    T.density (T.overlap.diagonalInput y) =
      Real.sqrt |(fderiv ℝ T.F (C.q i y)).det| *
      L.half (project (C.q i) (C.p i) t y) * R.half (project (C.q j) (C.p j) s y) := by
  let w := project (C.q i) (C.p i) t y
  let z := project (C.q i) (C.p i) t T.x.val
  change T.density (diagIndex z w,center (C.q i) (C.q j) (C.p j) s y) = _
  rw [density]
  have he : restoreInput z (diagIndex z w) = (0,w.1,w.2,w.2) := restore_index z _
  dsimp only
  rw [he]
  rfl

theorem right_half : ∀ᶠ y in 𝓝 T.x.val,
    R.half (project (C.q j) (C.p j) s y) = halfFactor (C.q j) (C.p j) s y := by
  have hp := ((Inertia.canonical T.lifted).derivative s).continuousAt
  have h₀ : project (C.q j) (C.p j) s T.x.val = T.v := by
    rw [T.matching.projects]
    change project (C.q j) (C.p j) s (shift T.k T.x).val = _
    rw [← T.hr]
    exact (R.patch.good T.v T.hv).1.2.2.1
  have hv := R.patch.opened.eventually_mem T.hv
  rw [← h₀] at hv
  filter_upwards [hp.eventually hv,T.lifted.source,T.matching.near] with y hy hz hm
  let δ := latticeMap d T.k
  have he : R.patch.z (project (C.q j) (C.p j) s y) = y + (δ,0) := sub_eq_iff_eq_add.mp hz
  have hq := hm.position.fderiv_eq (𝕜 := ℝ)
  have hP := hm.momentum.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hq hP
  rw [R.normalization _ hy,he]
  simp only [halfFactor,PhaseBridge.jac,δ,← hq,← hP]

theorem density_near : ∀ᶠ y in 𝓝 T.x.val,
    T.density (T.overlap.diagonalInput y) = T.overlap.scaleDensity y := by
  have hp := ((Inertia.canonical T.left).derivative t).continuousAt
  have h₀ : project (C.q i) (C.p i) t T.x.val = T.u := by
    rw [← T.hl]
    exact (L.patch.good T.u T.hu).1.2.2.1
  have hu := L.patch.opened.eventually_mem T.hu
  rw [← h₀] at hu
  filter_upwards [hp.eventually hu,T.left.source,T.right_half] with y hy hz hr
  change L.patch.z _ = _ at hz
  rw [T.on_diagonal,L.normalization _ hy,hz,hr]
  rfl

end BerryTabor.Canonical.Calibration.Configurations.Pair
