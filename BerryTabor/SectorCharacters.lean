module

public import BerryTabor.SectorSupport
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section


/-! # Characters for the finite subgroup of translations by N-torsion points -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


abbrev Group (d N : ℕ) := Fin d → ZMod N

def vector (g : Group d N) : UnitAddTorus (Fin d) := fun i => ZMod.toAddCircle (g i)

theorem effective {g h : Group d N} (he : vector g = vector h) : g = h :=
  funext fun i => (ZMod.toAddCircle_injective N) (congrFun he i)

theorem group_card (d N : ℕ) [NeZero N] : Fintype.card (Group d N) = N^d := by
  simp [Group,ZMod.card]

def value (r : Label d) (g : Group d N) : ℂ := mFourier r (vector g)

theorem value_factor (k : ℤ) (x : ZMod N) : AddCircle.fourier k (ZMod.toAddCircle x) =
    ((ZMod.toAddCircle ((k : ZMod N) * x)).toCircle : ℂ) := by
  rw [AddCircle.fourier_apply,← map_zsmul,zsmul_eq_mul]

theorem value_single (r : Label d) (i : Fin d) : value r (Pi.single i (1 : ZMod N)) =
    ((ZMod.toAddCircle ((r i) : ZMod N)).toCircle : ℂ) := by
  simp only [value,mFourier, ContinuousMap.coe_mk, vector, value_factor]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp


def coset (N : ℕ) [NeZero N] (r : Label d) : Label d ↪ Label d where
  toFun k i := N * k i + r i
  inj' := by
    intro k l he
    have hh : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact funext fun i => mul_left_cancel₀ hh (add_right_cancel (congrFun he i))

theorem same_character (r k : Label d) :
    (∀ g : Group d N, value r g = value k g) ↔ k ∈ range (coset N r) := by
  constructor
  · intro h
    have hl (i : Fin d) : ∃ t : ℤ, k i - r i = N * t := by
      have hh := h (Pi.single i 1)
      rw [value_single,value_single] at hh
      have hc := ZMod.toAddCircle_inj.mp
        (AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective hh))
      exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hc)
    choose t ht using hl
    exact ⟨t,funext fun i => (eq_sub_iff_add_eq.mp (ht i).symm)⟩
  rintro ⟨l,rfl⟩ g
  simp only [value,mFourier, ContinuousMap.coe_mk, vector, value_factor]
  apply Finset.prod_congr rfl
  intro i _
  have he : ((coset N r l i : ℤ) : ZMod N) = (r i : ZMod N) := by
    change (((N:ℤ)*l i+r i:ℤ) : ZMod N) = _
    simp
  rw [he]

end BerryTabor.Sector
