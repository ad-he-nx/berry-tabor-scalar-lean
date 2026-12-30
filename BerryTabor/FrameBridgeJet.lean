module

public import BerryTabor.FrameBridgePolar
public import BerryTabor.ConcentrationRapidStar

@[expose] public section


/-!
# A finite zero-mode identity sufficient for the range estimate

Expand the forward Gram, energy and squared-energy compressions to order
d + 2K.  Multiply their coefficients in the existing Weyl calculus.
Only the constant angular Fourier mode of the resulting Schur difference
needs to vanish on the collar.  This is a finite list of identities of
symbols; in particular it contains neither a reverse operator nor an
estimate on an unknown physical graph family.
-/
open Set Filter Topology MeasureTheory

noncomputable section
namespace BerryTabor.Polar.DiagonalTest
open IntegralActions Symbol Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance frameBridgeJetSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance frameBridgeJetProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d K N : ℕ} {D : Set (Space d)} {θ : Offset d}
    {g c s : Series d} {G E S : Family (Operator d)}

def inverseProduct (G E : Family (Operator d)) (m : ℕ) : Family (Operator d) :=
  fun h => FrameBridge.invSum m (G h) * E h

def inverseJet (N : ℕ) (g c : Series d) : ℕ → Series d
  | 0 => 0
  | m+1 => c + (inverseJet N g c m - RapidModes.productSeq N g (inverseJet N g c m))

theorem inverse_succ (G E : Family (Operator d)) (m : ℕ) :
    inverseProduct G E (m+1) = E + (inverseProduct G E m - G * inverseProduct G E m) := by
  funext h
  change FrameBridge.invSum (m+1) (G h) * E h =
    E h + (FrameBridge.invSum m (G h) * E h - G h * (FrameBridge.invSum m (G h) * E h))
  have hs : FrameBridge.invSum (m+1) (G h) =
      (1 - G h) * FrameBridge.invSum m (G h) + 1 := by
    rw [FrameBridge.invSum,Finset.sum_range_succ',FrameBridge.invSum,Finset.mul_sum,pow_zero]
    simp only [pow_succ']
  rw [hs,add_mul,one_mul,mul_assoc,sub_mul,one_mul,add_comm]

theorem inverse_rep (hg : RapidModes.Represents θ N G g) (hc : RapidModes.Represents θ N E c)
    (m : ℕ) : RapidModes.Represents θ N (inverseProduct G E m) (inverseJet N g c m) := by
  induction m with
  | zero =>
    have hz : inverseProduct G E 0 = 0 := by
      funext h
      simp [inverseProduct,FrameBridge.invSum]
    rw [hz,inverseJet]
    exact .of_error _ Remainder.zero
  | succ m ih =>
    rw [inverse_succ,inverseJet]
    exact hc.add (rep_sub ih (hg.mul ih))

def schurJet (N m : ℕ) (g c s : Series d) : Series d :=
  s - RapidModes.productSeq N (fun i => Toroidal.adj (c i)) (inverseJet N g c (m+m))

def schurOp (m : ℕ) (G E S : Family (Operator d)) : Family (Operator d) :=
  S - star E * inverseProduct G E (m+m)

theorem schur_rep (hg : RapidModes.Represents θ N G g) (hc : RapidModes.Represents θ N E c)
    (hs : RapidModes.Represents θ N S s) (m : ℕ) :
    RapidModes.Represents θ N (schurOp m G E S) (schurJet N m g c s) :=
  rep_sub hs (hc.star.mul (inverse_rep hg hc (m+m)))

theorem zero_mode_bound (hs : RapidModes.Represents θ N S s)
    (hz : ∀ i < N, ∀ x ∈ D, s i () x 0 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ z : Label d, actionPoint θ h z ∈ D →
      ‖inner ℂ (e () (integerAction d z)) (S h (e () (integerAction d z)))‖ ≤ B*h^N := by
  obtain ⟨B,hB,hb⟩ := hs.error
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh z hx
  have he := RapidModes.expand_entry θ h N hs.nice () (integerAction d z) 0
  rw [add_zero] at he
  have hv : mid θ h 0 () (integerAction d z) = actionPoint θ h z := by
    simp [mid,actionPoint]
  rw [Finset.sum_eq_zero (fun i hi => by rw [hv,hz i (Finset.mem_range.mp hi) _ hx,mul_zero])] at he
  rw [← sub_zero (inner ℂ _ _), ← he, ← inner_sub_right, ← sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e_norm,one_mul]
  exact ((S h - expand θ N s h).le_opNorm _).trans (by rw [e_norm,mul_one]; exact hh)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A L : Map (Angular.Physical d) Y}

theorem schur_entry (A L : Map (Angular.Physical d) Y) (m : ℕ) (h : ℝ) (z : Label d) :
    FrameBridge.diagonal m (pair A A h) (pair A L h) (pair L L h) (mFourierLp 2 z) =
    RCLike.re (inner ℂ (e () (integerAction d z))
      (schurOp m (pair (fourier A) (fourier A)) (pair (fourier A) (fourier L))
        (pair (fourier L) (fourier L)) h (e () (integerAction d z)))) := by
  have hf : FrameBridge.gap (fourier A h) = FrameBridge.gap (A h) :=
    congrFun (defect_through (torusUnitary d) A) h
  have hdiag : FrameBridge.diagonal m (pair A A h) (pair A L h) (pair L L h)
      (mFourierLp 2 z) =
      FrameBridge.diagonal m (pair (fourier A) (fourier A) h)
        (pair (fourier A) (fourier L) h) (pair (fourier L) (fourier L) h)
        (e () (integerAction d z)) := by
    simp only [pair,FrameBridge.diagonal_eq,hf,fourier_apply]
  rw [hdiag,schurOp,Pi.sub_apply,Pi.mul_apply,Pi.star_apply,sub_apply,inner_sub_right,
    mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- All analytic estimates here are forward estimates at one finite
precision. The new compatibility test is on their coefficients only. -/
theorem of_jets
    (hg : RapidModes.Represents θ (d+(K+K)) (pair (fourier A) (fourier A)) g)
    (hc : RapidModes.Represents θ (d+(K+K)) (pair (fourier A) (fourier L)) c)
    (hs : RapidModes.Represents θ (d+(K+K)) (pair (fourier L) (fourier L)) s)
    (hz : ∀ i < d+(K+K), ∀ x ∈ D, schurJet (d+(K+K)) (K+d) g c s i () x 0 = 0) :
    DiagonalTest K D θ A L := by
  obtain ⟨B,hB,hb⟩ := zero_mode_bound (schur_rep hg hc hs (K+d)) hz
  intro T ht _
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh z hx
  rw [schur_entry]
  exact (RCLike.re_le_norm _).trans (hh z (ht hx))

end BerryTabor.Polar.DiagonalTest
