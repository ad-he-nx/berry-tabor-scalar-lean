module

public import BerryTabor.RarePhaseColumn
public import BerryTabor.RarePhaseTail

@[expose] public section


/-!
# Weak action columns of graph operators

On each coordinate piece, passive variables include configuration
variables and any auxiliary phase variables. The pairing can contain
coordinate densities, arbitrary h-dependent normalizations, and the
test vector. All equalities are eventually exact on every incoming
character.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open Nonstationary (Variables)
open RapidModes (TestCut)
open Angular (actionOperator)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d : ℕ} {D : Set (Space d)} {θ : Offset d}
    {T : Polar.Map (Angular.Physical d) Y}

structure Patch (Y : Type) (d : ℕ) where
  n : ℕ
  O : Set (Variables n)
  phase : Variables n × Space d → ℝ
  smooth : ContDiff ℝ ∞ phase
  weight : ℝ → Y → Variables n → ℂ
  integrable : ∀ h v, Integrable (weight h v)

namespace Patch

variable (C : Patch Y d) {a : Arg (Variables C.n) d → ℂ}

def Column (θ : Offset d) (a : Arg (Variables C.n) d → ℂ)
    (T : Polar.Map (Angular.Physical d) Y) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d, ∀ v,
    inner ℂ v (Polar.fourier T h (e () n)) =
      ∫ x, C.weight h v x * kernel C.phase a h (point θ h n) x

omit [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] in
theorem integrable_kernel (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (h : ℝ) (v : Y) (ξ : Space d) :
    Integrable (fun x => C.weight h v x * kernel C.phase a h ξ x) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hs.continuous
  have h₁ : Continuous (fun x => C.phase (x,ξ)) :=
    C.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have h₂ : Continuous (fun x => a (h,x,ξ)) :=
    hs.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hk : Continuous (kernel C.phase a h ξ) :=
    (cycle_smooth.continuous.comp (h₁.div_const h)).mul h₂
  refine (C.integrable h v).mul_bdd hk.aestronglyMeasurable (c := B) ?_
  filter_upwards with x
  rw [kernel,norm_mul,cycle_norm,one_mul]
  exact hB _

theorem lift (ht : C.Column θ a T) (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (b : Polar.Factor D) : C.Column θ (shifted C.phase a b) (b.lift θ T) := by
  filter_upwards [ht,self_mem_nhdsWithin] with h ht (hh : 0 < h)
  intro n v
  obtain ⟨s,hS⟩ := finite_column b θ hh n
  let z (k) := b.harmonics () (mid θ h k () n) k
  let g (k) (x) := kernel C.phase a h (point θ h (n+k)) x
  have hsum : (fun x => C.weight h v x * kernel C.phase (shifted C.phase a b) h
      (point θ h n) x) = fun x => ∑ k ∈ s, z k * (C.weight h v x * g k x) := by
    funext x
    rw [column_kernel C.smooth a b hh hS,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  rw [b.lift_apply,op_column b hS,map_sum,inner_sum,hsum,
    integral_finsetSum _ (fun k _ => (C.integrable_kernel hs hc h v
      (point θ h (n+k))).const_mul (z k))]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul,inner_smul_right,ht,integral_const_mul]

def localized (c : TestCut D) (a : Arg (Variables C.n) d → ℂ)
    (p : Arg (Variables C.n) d) : ℂ := (c.χ p.2.2 : ℂ) * a p

theorem cut (ht : C.Column θ a T) (c : TestCut D) :
    C.Column θ (C.localized c a) (Polar.after T (actionOperator θ c)) := by
  filter_upwards [ht] with h ht
  intro n v
  have he : Polar.fourier (Polar.after T (actionOperator θ c)) h (e () n) =
      (c.χ (point θ h n) : ℂ) • Polar.fourier T h (e () n) := by
    change T h (pulled (torusUnitary d) (c.A θ h) ((torusUnitary d).symm (e () n))) = _
    rw [pulled_symm,c.on_mode,map_smul,map_smul]
    rfl
  rw [he,inner_smul_right,ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernel,localized]
  ring

end Patch
end BerryTabor.PhaseShift
