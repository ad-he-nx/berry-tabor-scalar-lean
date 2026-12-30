module

public import BerryTabor.TransverseCombine
public import BerryTabor.RareAngularFourier

@[expose] public section


/-!
# Uniqueness of the diagonal value of the angular amplitude

At fixed frequency choose the two actions to differ by h times that
frequency. The limit at h = 0 reads off the Fourier transform on the
action diagonal. Fourier inversion then gives uniqueness pointwise.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.AngularOutput
open MeasureTheory Set Filter Topology Stationary
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ}

theorem diagonal_limit (B : AngularOutput d) (x w : E d) :
    Tendsto (fun h => B.evaluate h x (x - h • w)) (𝓝[>] (0:ℝ))
      (𝓝 (𝓕 (Morse.bundled B.compact B.smooth (0,x,x)) w)) := by
  have hc : Continuous (fun p => 𝓕 (Morse.bundled B.compact B.smooth p) w) := by
    have hu : Continuous (fun a : Amp d => 𝓕 a) := FourierTransform.continuous_fourier
    have hv := (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (E d) ℂ).continuous
    exact (hv.comp (hu.comp (Morse.continuous_bundled B.compact B.smooth))).eval_const w
  have ht : Tendsto (fun h : ℝ => (h,x,x - h • w)) (𝓝[>] 0) (𝓝 (0,x,x)) := by
    have he := (show Continuous (fun h : ℝ => (h,x,x - h • w)) by fun_prop).tendsto 0
    simpa using he.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  refine ((hc.tendsto _).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (angular_fourier B.smooth B.compact hh x (x - h • w) w (by abel)).symm

theorem diagonal_unique (A B : AngularOutput d)
    (he : ∀ h : ℝ, 0 < h → ∀ I J, A.evaluate h I J = B.evaluate h I J)
    (x y : E d) : A.b ((0,x,x),y) = B.b ((0,x,x),y) := by
  have hf : 𝓕 (Morse.bundled A.compact A.smooth (0,x,x)) =
      𝓕 (Morse.bundled B.compact B.smooth (0,x,x)) := by
    apply SchwartzMap.ext
    intro w
    have ha := A.diagonal_limit x w
    have hb := B.diagonal_limit x w
    refine tendsto_nhds_unique ha (hb.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (he h hh _ _).symm
  have hg := congrArg (fun v : Amp d => 𝓕⁻ v) hf
  simp only [FourierTransform.fourierInv_fourier_eq] at hg
  exact DFunLike.congr_fun hg y

end BerryTabor.Canonical.Transport.AngularOutput
