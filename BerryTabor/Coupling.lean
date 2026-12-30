module

public import BerryTabor.Linearize
public import BerryTabor.RareEvents

@[expose] public section


/-! # Coupling two spectra, including deleted labels and multiplicities -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

/-- Labels paired injectively on both sides. -/
structure Coupling (X Y : Spectrum) where
  J : Type
  finite : Fintype J
  left : J ↪ X.Label
  right : J ↪ Y.Label

attribute [instance] Coupling.finite

open scoped Classical in
def unused {I J : Type*} [Fintype I] [Fintype J] (f : J ↪ I) : Finset I :=
  (Finset.univ.map f)ᶜ

lemma unused_size {I J : Type*} [Fintype I] [Fintype J] (f : J ↪ I) :
    ((unused f).card : ℝ) = (Fintype.card I : ℝ) - (Fintype.card J : ℝ) := by
  classical
  rw [unused, Finset.card_compl, Finset.card_map, Finset.card_univ,
    Nat.cast_sub (Fintype.card_le_of_injective _ f.injective)]

lemma prod_delete {I J : Type*} [Fintype I] [Fintype J] (f : J ↪ I)
    (x : I → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    |(∏ i, x i) - ∏ j, x (f j)| ≤ ∑ i ∈ unused f, |x i - 1| := by
  classical
  have h := Rare.prod_distance (unused f) x (fun _ => 1) hx (by simp)
  rw [Finset.prod_const_one] at h
  have hprod : (∏ i, x i) = (∏ j, x (f j)) * ∏ i ∈ unused f, x i := by
    simpa only [Finset.prod_map, unused] using
      (Finset.prod_mul_prod_compl (Finset.univ.map f) x).symm
  have hunit := Rare.prod_unit Finset.univ (fun j => x (f j)) (fun _ => hx _)
  rw [hprod, ← mul_sub_one, abs_mul, abs_of_nonneg hunit.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hunit.2).trans h

namespace Coupling
variable {X Y : Spectrum} (m : Coupling X Y)

def size : ℝ := Fintype.card m.J
def defect : ℝ := (X.size - m.size) + (Y.size - m.size)
def Close (r : ℝ) : Prop := ∀ j, |X.level (m.left j) - Y.level (m.right j)| ≤ r

lemma size_le_left : m.size ≤ X.size := by
  unfold size Spectrum.size
  exact_mod_cast Fintype.card_le_of_injective _ m.left.injective

lemma size_le_right : m.size ≤ Y.size := by
  unfold size Spectrum.size
  exact_mod_cast Fintype.card_le_of_injective _ m.right.injective

lemma defect_nonneg : 0 ≤ m.defect :=
  add_nonneg (sub_nonneg.mpr m.size_le_left) (sub_nonneg.mpr m.size_le_right)

def charge (B : Band) (R t ε e : ℝ) : ℝ :=
  (∑ i ∈ unused m.left, B.cost R ε (X.level i) e) +
  (∑ i ∈ unused m.right, B.cost R ε (Y.level i) e) +
  t * ∑ j : m.J, B.cost R ε (Y.level (m.right j)) e

lemma charge_nonneg (B : Band) (R : ℝ) {t : ℝ} (ht : 0 ≤ t) (ε e : ℝ) :
    0 ≤ m.charge B R t ε e :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => B.cost_nonneg _ _ _ _)
    (Finset.sum_nonneg fun _ _ => B.cost_nonneg _ _ _ _))
    (mul_nonneg ht (Finset.sum_nonneg fun _ _ => B.cost_nonneg _ _ _ _))

lemma charge_integrable (B : Band) (R t ε : ℝ) :
    Integrable (m.charge B R t ε) B.μ :=
  ((B.sum_cost_integrable (unused m.left) X.level R ε).add
   (B.sum_cost_integrable (unused m.right) Y.level R ε)).add
   ((B.sum_cost_integrable Finset.univ (fun j => Y.level (m.right j)) R ε).const_mul t)

lemma integral_charge (B : Band) {R t ε : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    (∫ e, m.charge B R t ε e ∂B.μ) ≤ B.rate R * (ε*m.defect + t*(ε*m.size)) := by
  have i₁ := B.sum_cost_integrable (unused m.left) X.level R ε
  have i₂ := B.sum_cost_integrable (unused m.right) Y.level R ε
  have i₃ := B.sum_cost_integrable Finset.univ (fun j => Y.level (m.right j)) R ε
  unfold charge
  have i₁₂ := i₁.add i₂
  erw [integral_add i₁₂ (i₃.const_mul t), integral_add i₁ i₂, integral_const_mul]
  refine (add_le_add (add_le_add (B.sum_cost_le _ _ hR hε) (B.sum_cost_le _ _ hR hε))
    (mul_le_mul_of_nonneg_left (B.sum_cost_le _ _ hR hε) ht)).trans ?_
  rw [unused_size, unused_size, Finset.card_univ]
  unfold defect size Spectrum.size
  exact le_of_eq (by ring)

end Coupling
end BerryTabor
