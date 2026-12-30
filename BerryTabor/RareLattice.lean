module

public import BerryTabor.RareFace
public import BerryTabor.RareAffineGrid

@[expose] public section


/-!
# Shifted cubes as regular lattices

The separation is the sup norm in action coordinates. The first coordinate
is the longitudinal one, after relabeling on each chart. All estimates are
independent of the lattice shift.
-/

open Filter MeasureTheory Set

noncomputable section

namespace BerryTabor.Rare.Box

variable {I Q : Type} {s : Finset I} {d n : ℕ} {h r t m : ℝ}

lemma coordinate_max (x y : Point (d+1)) :
    ∃ k, ‖y-x‖ ≤ |y k-x k| := by
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun k => |y k-x k|) Finset.univ_nonempty
  refine ⟨k, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact hk _ (Finset.mem_univ _)

lemma coordinate_le (x y : Point d) (k : Fin d) : |y k-x k| ≤ ‖y-x‖ := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (y-x) k

lemma core_diameter {x y z : Point d} (hr : 0 ≤ r) (hy : y ∈ core x r)
    (hz : z ∈ core x r) : ‖y-z‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun k => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have h1 := hy.2 k
  have h2 := hz.2 k
  unfold shift at h1 h2
  constructor <;> linarith only [h1,h2,hy.1 k,hz.1 k]

namespace Patch

variable (P : Patch I s d h r)

lemma gap (hh : 0 ≤ h) (i j : I) (k : Fin d) :
    |P.point j k - P.point i k| = h * |(P.label j k : ℝ) - P.label i k| := by
  unfold point site
  rw [← mul_sub,add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg hh]

lemma separate (hh : 0 < h) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    h ≤ ‖P.point j - P.point i‖ := by
  have hu : ∃ k, P.label j k ≠ P.label i k := by
    by_contra! h
    exact hne (P.inj hj hi (funext h))
  obtain ⟨k,hk⟩ := hu
  have h1 : (1 : ℝ) ≤ |(P.label j k : ℝ) - P.label i k| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  refine le_trans ?_ (coordinate_le (P.point i) (P.point j) k)
  rw [P.gap hh.le]
  exact le_mul_of_one_le_right hh.le h1

lemma point_distance (hh : 0 ≤ h) {i : I} {z : Point d} (hz : z ∈ P.clipped i) :
    ‖P.point i - z‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg hh).mpr fun k => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact tile_offset hz.1 k

end Patch

/-- Longitudinal action slice through x. -/
def along (x : Point (n+1)) (u : ℝ) : Point (n+1) :=
  Fin.cons (α := fun _ => ℝ) u (fun k => x k.succ)

lemma along_mem {a x : Point (n+1)} (hx : x ∈ core a r) {u : ℝ}
    (hu : u ∈ Icc (a 0) (a 0+r)) : along x u ∈ core a r := by
  constructor <;> intro k <;> cases k using Fin.cases
  · exact hu.1
  · exact hx.1 _
  · exact hu.2
  · exact hx.2 _

lemma along_eq {x y : Point (n+1)} (he : ∀ i : Fin n, x i.succ = y i.succ) :
    along x (y 0) = y := by
  ext i
  cases i using Fin.cases
  · rfl
  · exact he _

/-- A derivative bound along the longitudinal coordinate. -/
def Slope (H : Point (n+1) → ℝ) (x : Point (n+1)) (r m : ℝ) : Prop :=
  ∀ y ∈ core x r, DifferentiableAt ℝ (H ∘ along y) (y 0) ∧ m ≤ |deriv (H ∘ along y) (y 0)|

lemma Slope.bound {H : Point (n+1) → ℝ} {a x y : Point (n+1)}
    (hs : Slope H a r m) (hx : x ∈ core a r) (hy : y ∈ core a r)
    (he : ∀ i : Fin n, x i.succ = y i.succ) : m * |x 0-y 0| ≤ |H x-H y| := by
  have hi {u : ℝ} (hu : u ∈ uIcc (x 0) (y 0)) :=
    along_mem hx (uIcc_subset_Icc (show x 0 ∈ Icc (a 0) (a 0+r) from ⟨hx.1 _,hx.2 _⟩)
      (show y 0 ∈ Icc (a 0) (a 0+r) from ⟨hy.1 _,hy.2 _⟩) hu)
  have he' (u : ℝ) : along (along x u) = along x := rfl
  have hu (u : ℝ) (h : u ∈ uIcc (x 0) (y 0)) :
      DifferentiableAt ℝ (H ∘ along x) u ∧ m ≤ |deriv (H ∘ along x) u| := by
    have hh := hs _ (hi h)
    rw [he', show along x u 0 = u by rfl] at hh
    exact hh
  have ht := slope_from_deriv (fun z hz => (hu z hz).1) (fun z hz => (hu z hz).2)
  rw [Function.comp_apply, Function.comp_apply, along_eq he, along_eq (x := x)
    (y := x) (fun _ => rfl)] at ht
  exact ht

namespace Patches

variable {active : Q → Finset I} (P : Patches I Q active (n+2) h r)
    (H : Q → Point (n+2) → ℝ)

def lattice : Lattice Q I n where
  active := active
  x q i k := (P.data q).label i k.succ
  z q i := (P.data q).label i 0
  H q i := H q ((P.data q).point i)
  δ q i j := ‖(P.data q).point j - (P.data q).point i‖
  inj := by
    intro q i hi j hj hx hz
    refine (P.data q).inj hi hj (funext fun k => ?_)
    cases k using Fin.cases
    · exact hz
    · exact congrFun hx _

lemma regular (hh : 0 < h) (hs : ∀ q, Slope (H q) (P.data q).x (P.side q) m) :
    (P.lattice H).Regular h r m := by
  have hb (q : Q) (i : I) (hi : i ∈ active q) (j : I) (hj : j ∈ active q) :
      ‖(P.data q).point j - (P.data q).point i‖ ≤ r :=
    (core_diameter (hh.le.trans (P.large q)) ((P.data q).inside j hj)
      ((P.data q).inside i hi)).trans (P.small q)
  constructor
  · intro q i hi j hj hne
    exact ⟨(P.data q).separate hh hi hj hne,hb q i hi j hj⟩
  · intro q i hi j hj _ k
    unfold lattice
    dsimp only
    rw [← (P.data q).gap hh.le]
    exact coordinate_le _ _ _
  · intro q i hi j hj
    unfold lattice
    dsimp only
    rw [← (P.data q).gap hh.le]
    exact (coordinate_le _ _ _).trans (hb q j hj i hi)
  · intro q i hi j hj hx
    unfold lattice at *
    dsimp only at hx ⊢
    rw [← (P.data q).gap hh.le]
    refine (hs q).bound ((P.data q).inside i hi) ((P.data q).inside j hj) ?_
    intro k
    change h * (((P.data q).label i k.succ : ℝ) + _) =
      h * (((P.data q).label j k.succ : ℝ) + _)
    rw [show (P.data q).label i k.succ = (P.data q).label j k.succ from congrFun hx k]

end Patches
end BerryTabor.Rare.Box
