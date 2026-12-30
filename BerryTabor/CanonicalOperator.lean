module

public import BerryTabor.CanonicalScale
public import BerryTabor.CanonicalAngularExpansion
public import BerryTabor.RarePhaseSynthesis

@[expose] public section


/-! # A local operator on the genuine angular Hilbert space -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box (Label)



variable (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)


open PhaseShift UnitAddTorus

def vectors (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (t : ℝ) (θ : Offset m) : Columns (PhysicalSpace m) m :=
  fun h n => vector hs ha ka t h (point θ h n)

theorem finite_vectors (t : ℝ) (θ : Offset m) {h : ℝ} (hh : 0 < h) :
    (Function.support (vectors hs ha ka t θ h)).Finite := by
  let f (u : Input m) := u.2.2.2
  have hk : IsCompact (f '' tsupport a) := ka.image (by unfold f; fun_prop)
  refine (finite_points θ hh hk).subset ?_
  intro n hn
  by_contra hv
  have he (x η : E m) : a (h,x,η,point θ h n) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => hv ⟨_,hy,rfl⟩)
  have hz : rawVector hs ha ka t h (point θ h n) = 0 := by
    apply Lp.ext
    filter_upwards [(state_mem hs ha ka t h (point θ h n)).coeFn_toLp,Lp.coeFn_zero ℂ 2
      (volume : Measure (E m))] with x hx hx'
    rw [rawVector,hx,hx']
    simp [state,Left.wave,he]
  exact hn (by simp [vectors,vector,hz])

def operator (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (t : ℝ) (θ : Offset m) := synth (vectors hs ha ka t θ)

theorem operator_column (t : ℝ) (θ : Offset m) {h : ℝ} (hh : 0 < h) (z : Label m) :
    operator hs ha ka t θ h (mFourierLp 2 z) =
      vector hs ha ka t h (Polar.actionPoint θ h z) := by
  rw [← Polar.fourier_apply,operator,synth_apply (finite_vectors hs ha ka t θ hh)]
  rfl

end BerryTabor.Canonical