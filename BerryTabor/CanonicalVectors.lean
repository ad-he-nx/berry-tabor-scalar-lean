module

public import BerryTabor.CanonicalNormalized
public import BerryTabor.MatchingLocalFourierSmoothPacket

@[expose] public section


/-! # A canonical column as a vector of the configuration Hilbert space -/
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

abbrev PhysicalSpace (m : ℕ) := Lp ℂ 2 (volume : Measure (E m))

variable (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)


include hs ha ka in
theorem state_mem (t h : ℝ) (J : E m) : MemLp (state S t a h J) 2 volume := by
  rw [funext (state_eq hs ha t h J)]
  apply (smooth_packet _ (smooth_phase hs t) ha ka h).continuous.memLp_of_hasCompactSupport
  exact (ka.image (continuous_fst.comp continuous_snd)).of_isClosed_subset
    (isClosed_tsupport _) (support_packet _ _ ka h)

def rawVector (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (t h : ℝ) (J : E m) : PhysicalSpace m :=
  (state_mem hs ha ka t h J).toLp _

theorem raw_inner (t h : ℝ) (I J : E m) :
    inner ℂ (rawVector hs ha ka t h I) (rawVector hs hc kc t h J) = pairing S t a c h I J := by
  rw [L2.inner_def,pairing]
  apply integral_congr_ae
  filter_upwards [(state_mem hs ha ka t h I).coeFn_toLp,(state_mem hs hc kc t h J).coeFn_toLp]
    with x hx hy
  rw [rawVector,rawVector,hx,hy,RCLike.inner_apply']

end BerryTabor.Canonical
