module

public import BerryTabor.ChangeSignatureDeck

@[expose] public section


/-! # The factors of every configuration chart are fourth roots of unity -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov Maslov.Geometry Real
open scoped ContDiff

variable {d : ℕ} {a : E d × E d} {s t : ℝ} {q p Q P : E d × E d → E d}
    {F : E d → E d}

theorem even_chart (σ : Fin (d+d) → ℝ) (hs : ∀ i, σ i = -1 ∨ σ i = 1) :
    (Circle.exp (π/4 * ∑ i, σ i))^4 = 1 := by
  have he (i) : Maslov.inertia (σ i) = σ i := by
    rcases hs i with hi|hi <;> norm_num [Maslov.inertia,hi]
  have hi := Maslov.inertia_count σ
  simp only [he,Fintype.card_fin,Nat.cast_add] at hi
  rw [← Circle.exp_natCast_mul,hi]
  convert Circle.exp_int_mul_two_pi (({i | 0 < σ i}.ncard : ℤ) - d) using 2
  push_cast
  ring

theorem relative_fourth (G : Generator q p a t) (H : Generator Q P a s)
    (hf : Change q p Q P a F) :
    (phaseAt q p t a * (phaseAt Q P s a)⁻¹)^4 = 1 := by
  obtain ⟨S,hS,h⟩ := H.extend
  let R : Generator Q P a s := ⟨H.pos,H.z,S,H.source,h⟩
  let e := Bilinear.split d
  obtain ⟨g,hg,he,hc,D,hD⟩ := extended G R F e hf hS
  obtain ⟨c⟩ := Morse.joint_exists D hg hc hD
  have h₀ := chart_comparison G R e hf hS (Morse.smooth_slice hg 0)
    (germ_slice G R F e he).self_of_nhds (c.chart c.base_zero)
  have he' := even_chart _ (c.chart c.base_zero).signs
  rw [h₀,← ratio (1 : Circle)] at he'
  simpa only [corrected,one_mul] using he'

theorem chartWeight_fourth {D : Set (E d)} (C : Geometry D q p) (f : C.Branch)
    {x : Cover D} (H : Generator Q P x.val s) (hf : Change q p Q P x.val F) :
    chartWeight C f Q P s x ^ 4 = 1 := by
  obtain ⟨u,⟨G⟩⟩ := (available C x).exists
  have hh := congrArg (fun z : Circle => z⁻¹) (relative_fourth G H hf)
  simp only [← inv_pow,mul_inv,inv_inv,inv_one] at hh
  rw [chartWeight,corrected,reference_eq C f G,gauge,mul_assoc,mul_pow,C.fourth f G,one_mul]
  exact hh

end BerryTabor.Canonical.Transport.Inertia
