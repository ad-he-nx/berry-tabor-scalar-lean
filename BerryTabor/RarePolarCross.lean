module

public import BerryTabor.RarePolarRange

@[expose] public section


/-!
# Off-diagonal control survives polynomial normalization

The mixed Gram product is small on the original larger cutoffs.
Inserting these cutoffs into the normalized word costs the two
localization remainders. There is no global orthogonality assumption.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K n : ℕ} {A A' : Map F Y} {S T X Z B D : Family (Operators F)}

theorem pair_bound (ha : Remainder 0 (pair A A)) (hb : Remainder 0 (pair A' A')) :
    Remainder 0 (pair A A') := by
  obtain ⟨C,hC,hc⟩ := bounded_of_gram ha
  obtain ⟨E,hE,he⟩ := bounded_of_gram hb
  refine ⟨C*E,by positivity,?_⟩
  filter_upwards [hc,he] with h hh hh'
  rw [pair,pow_zero,mul_one]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul hh hh' (norm_nonneg _) hC

theorem overlap_pair (A A' : Map F Y) (X Z : Family (Operators F)) :
    Overlap A A' X Z = star X * pair A A' * Z := by
  funext h
  rw [Overlap,ContinuousLinearMap.adjoint_comp]
  rfl

theorem cross_localized (ha : Remainder 0 (pair A A)) (hb : Remainder 0 (pair A' A'))
    (hx : Remainder 0 X) (hz : Remainder 0 Z)
    (hB : Remainder 0 B)
    (hx' : Remainder n ((1-B)*X)) (hz' : Remainder n ((1-D)*Z))
    (h : Remainder n (Overlap A A' B D)) :
    Remainder n (Overlap A A' X Z) := by
  rw [overlap_pair] at h ⊢
  let M := pair A A'
  have hm := pair_bound ha hb
  have he : star X * M * Z = star ((1-B)*X)*M*Z + star (B*X)*M*((1-D)*Z)
      + star X*(star B*M*D)*Z := by
    rw [sub_mul,one_mul,sub_mul,one_mul,star_sub,sub_mul,sub_mul,mul_sub,star_mul B X]
    simp only [mul_assoc]
    abel
  rw [he]
  have h₁ := (hx'.star.mul hm).mul hz
  have h₂ := (((hB.mul hx).star.mul hm).mul hz')
  have h₃ := (hx.star.mul h).mul hz
  rw [Nat.zero_add] at h₂ h₃
  exact (h₁.add h₂).add h₃

theorem cross_corrected (ha : Remainder 0 (pair A A)) (hb : Remainder 0 (pair A' A'))
    (hs : Remainder 0 S) (ht : Remainder 0 T)
    (hB : Remainder 0 B)
    (hx : Remainder n ((1-B)*(correction K (pair A A)*S)))
    (hz : Remainder n ((1-D)*(correction K (pair A' A')*T)))
    (h : Remainder n (Overlap A A' B D)) :
    Remainder n (Overlap (corrected K A) (corrected K A') S T) := by
  have he : Overlap (corrected K A) (corrected K A') S T =
      Overlap A A' (correction K (pair A A)*S) (correction K (pair A' A')*T) := by
    funext h
    rfl
  rw [he]
  exact cross_localized ha hb ((bounded_eval ha (poly K)).mul hs)
    ((bounded_eval hb (poly K)).mul ht) hB hx hz h

end BerryTabor.Polar
