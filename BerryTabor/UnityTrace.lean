module

public import BerryTabor.UnityReading

@[expose] public section


/-!
# The scalar trace on an arbitrary meeting

The normalizing denominator is fixed by the two original patches
and their configuration change. It is independent of every stationary
chart and every amplitude split.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
namespace Connection
variable (T : Connection L R)

def density := densityFactor L.q L.p R.q R.p T.F R.t L.t

def denominator (x : E d × E d) := units L R * (T.density x:ℂ)

open scoped Classical in
def trace (a : Arena d → ℂ) (x : E d × E d) :=
  if L.both R x then a (L.point R x) / T.denominator x else 0

theorem denominator_ne {x : E d × E d} (hx : L.both R x) : T.denominator x ≠ 0 := by
  let U := (T.reading hx).U
  obtain ⟨X,hX,m,hm,_⟩ := U.principal
  have he : m x * T.density x = 1 :=
    density_cancels R.G.pos L.G.pos (hm _ (mem_of_mem_nhds hX)).2
      (T.change x hx).regular.self_of_nhds
  have h₀ : T.density x ≠ 0 := right_ne_zero_of_mul (he.trans_ne one_ne_zero)
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (Circle.coe_ne_zero L.unit))
    (Circle.coe_ne_zero R.unit)) (Complex.ofReal_ne_zero.mpr h₀)

theorem scalar_identity {p u f z : ℂ} {m r : ℝ} (hc : u * p * f = 1) (hm : m * r = 1)
    (hne : u * (r:ℂ) ≠ 0) : p * (m • (z * f)) = z / (u * (r:ℂ)) := by
  apply (eq_div_iff hne).mpr
  rw [Complex.real_smul]
  calc
    _ = z * (u*p*f) * ((m:ℂ) * (r:ℂ)) := by ring
    _ = z := by rw [hc,← Complex.ofReal_mul,hm,Complex.ofReal_one,mul_one,mul_one]

theorem trace_inside {x y : E d × E d} (hx : L.both R x)
    (a : Arena d → ℂ) (m : ℝ)
    (hm : leadingMagnitude L.q L.p R.q R.p T.F R.t L.t y m)
    (hi : L.read (L.point R y) = y)
    (hs : ∀ u ∈ tsupport a, L.both R (L.read u)) :
    ((T.reading hx).U.phaseCorrection:ℂ) *
      (m • (T.reading hx).pull a ((T.reading hx).U.diagonalInput y)) = T.trace a y := by
  rw [T.pull_point hx a y,trace]
  split
  next hy =>
    have he : m * T.density y = 1 :=
      density_cancels R.G.pos L.G.pos hm (T.change y hy).regular.self_of_nhds
    exact scalar_identity (T.cancellation hx) he (T.denominator_ne hy)
  next hy =>
    have hz : L.point R y ∉ tsupport a := fun h => hy (hi ▸ hs _ h)
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,smul_zero,mul_zero]

theorem trace_outside {a : Arena d → ℂ} {X : Set (E d × E d)} {y : E d × E d}
    (hs : ∀ u ∈ tsupport a, L.read u ∈ X) (hy : y ∉ X) : T.trace a y = 0 := by
  rw [trace]
  split
  next h =>
    have hz : L.point R y ∉ tsupport a :=
      fun hh => hy ((L.read_point R _ h.1) ▸ hs _ hh)
    rw [image_eq_zero_of_notMem_tsupport hz,zero_div]
  rfl

theorem trace_split {n : ℕ} {a r : Arena d → ℂ} {b : Fin n → Arena d → ℂ}
    (hr : ∀ u ∈ tsupport r, ¬ stationary T.φ u) (he : a = r + ∑ i, b i) (x : E d × E d) :
    T.trace a x = ∑ i, T.trace (b i) x := by
  classical
  by_cases hx : L.both R x
  · have hz : L.point R x ∉ tsupport r := fun h => hr _ h (T.critical hx)
    simp only [trace,ite_eq_left hx,he,Pi.add_apply,Finset.sum_apply,
      image_eq_zero_of_notMem_tsupport hz,zero_add,Finset.sum_div]
  simp [trace,hx]

end Connection
end BerryTabor.Canonical.Unity
