module

public import BerryTabor.OverlapRemainder
public import BerryTabor.RarePolarDifferences

@[expose] public section


/-! # Exact measurement of a localized term on the action lattice -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open MeasureTheory Set Filter Topology Stationary Toroidal
open Rare.Box (Label)
open scoped ContDiff

variable {d : ℕ} {a : Arena d → ℂ} {φ : Arena d → ℝ} {θ : Offset d}

def encode (y : E d × E d) (x : Arena d) : Data d :=
  (index y (x.1.1,x.2.1,x.1.2.1,x.1.2.2),x.2.2)

def unpack (y : E d × E d) (v : Data d) : Arena d :=
  let u := restoreInput y v.1
  ((u.1,u.2.2.1,u.2.2.2),u.2.1,v.2)

theorem unpack_smooth (y : E d × E d) : ContDiff ℝ ∞ (unpack y) := by
  unfold unpack restoreInput
  fun_prop

theorem encode_continuous (y : E d × E d) : Continuous (encode y) := by
  unfold encode index
  fun_prop

theorem unpack_encode (y : E d × E d) (x : Arena d) :
    unpack y (encode y x) = x := by simp [unpack,encode,restore_index]

theorem encode_unpack (y : E d × E d) (x : Data d) :
    encode y (unpack y x) = x := by ext <;> simp [unpack,encode,index,restoreInput]

def character (U : Overlap d) (x : Arena d) :=
  Bilinear.oscillation x.1.1
    (phase U.H.S U.s (U.F x.2.2.1,x.2.2.2,x.1.2.2) -
     phase U.G.S U.t (x.2.2.1,x.2.1,x.1.2.1))

def sampled (θ : Offset d) (x : Arena d) :=
  0 < x.1.1 ∧ ∃ z w : Label d,
    x.1.2.1 = Polar.actionPoint θ x.1.1 (z+w) ∧ x.1.2.2 = Polar.actionPoint θ x.1.1 z

structure Reading (θ : Offset d) (φ : Arena d → ℝ) (x : Arena d) where
  U : Overlap d
  centered : encode (project U.q U.p U.t U.a) x = U.base
  factor : Arena d → ℂ
  smooth : ContDiff ℝ ∞ factor
  agrees : ∀ᶠ u in 𝓝 x, sampled θ u →
    Nonstationary.wave (slice φ u.1) u.1.1 u.2 = factor u * character U u

namespace Reading
variable {x : Arena d} (R : Reading θ φ x)

def region : Set (Arena d) := {u | encode (project R.U.q R.U.p R.U.t R.U.a) u ∈ R.U.domain ∧
  (sampled θ u → Nonstationary.wave (slice φ u.1) u.1.1 u.2 = R.factor u * character R.U u)}

theorem near : R.region ∈ 𝓝 x := by
  have he := (encode_continuous (project R.U.q R.U.p R.U.t R.U.a)).continuousAt (x := x)
  exact inter_mem (he.preimage_mem_nhds (R.centered.symm ▸ R.U.near)) R.agrees

def pull (a : Arena d → ℂ) : Data d → ℂ :=
  (a * R.factor) ∘ unpack (project R.U.q R.U.p R.U.t R.U.a)

theorem support (hc : HasCompactSupport a) (hi : tsupport a ⊆ R.region) :
    tsupport (R.pull a) ⊆ R.U.domain := by
  let y := project R.U.q R.U.p R.U.t R.U.a
  refine (closure_minimal ?_ (hc.image (encode_continuous y)).isClosed).trans ?_
  · intro u hu
    exact ⟨unpack y u,subset_closure (left_ne_zero_of_mul (show a (unpack y u) * R.factor (unpack y u) ≠ 0
      from hu)),encode_unpack y u⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hi hz).1

def term (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hi : tsupport a ⊆ R.region) :
    Term d := ⟨R.U,R.pull a,R.support hc hi,(ha.mul R.smooth).comp (unpack_smooth _)⟩

end Reading

theorem integrable (hp : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (u : PairBase d) (h : ℝ) :
    Integrable (fun v => slice a u v * Nonstationary.wave (slice φ u) h v) := by
  have hs : HasCompactSupport (slice a u) :=
    HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
      (fun x hx => ⟨(u,x),subset_closure hx,rfl⟩)
  exact Nonstationary.integrable ((family hp).smooth u) ((family ha).smooth u) hs h

theorem Reading.evaluation {x : Arena d} (R : Reading θ φ x)
    (hp : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hi : tsupport a ⊆ R.region) {h : ℝ} (hh : 0 < h) (z w : Label d) :
    let T := R.term ha hc hi
    let I := Polar.actionPoint θ h (z+w)
    let J := Polar.actionPoint θ h z
    value φ a h I J = T.U.contribution T.A h I J := by
  intro T I J
  change _ = R.U.contribution (R.pull a) h I J
  unfold value Nonstationary.osc Overlap.contribution mixed
  congr 1
  rw [show (volume : Measure (Integration d)) = volume.prod volume from rfl,
    integral_prod _ (integrable hp ha hc (h,I,J) h)]
  apply integral_congr_ae
  filter_upwards with η
  apply integral_congr_ae
  filter_upwards with b
  let u : Arena d := ((h,I,J),η,b)
  let y := project R.U.q R.U.p R.U.t R.U.a
  change a u * Nonstationary.wave (slice φ u.1) u.1.1 u.2 =
    (a * R.factor) (unpack y (encode y u)) * character R.U u
  rw [unpack_encode,Pi.mul_apply,mul_assoc]
  by_cases hu : a u = 0
  · rw [hu,zero_mul,zero_mul]
  exact congrArg (a u * ·) ((hi (subset_closure hu)).2 ⟨hh,z,w,rfl,rfl⟩)
end BerryTabor.Canonical.Transport.Integral
