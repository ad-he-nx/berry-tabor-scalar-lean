module

public import BerryTabor.RarePolar
public import BerryTabor.RareRapidEgorov

@[expose] public section


/-!
# Elliptic range test for a preliminary graph quantizer

Only the projection A* on the physical side is tested. It detects the
range of the graph and its image under the physical operator on a large
cutoff, up to loss controlled by the portions outside the cutoff.
There is no choice of a conjugated operator in the test.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol
open ContinuousLinearMap (adjoint)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : ℕ}

abbrev Map (F Y : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] := Family (F →L[ℂ] Y)

def pair (A L : Map F Y) : Family (Operators F) :=
  fun h => (adjoint (A h)).comp (L h)

def after (A : Map F Y) (T : Family (Operators F)) : Map F Y :=
  fun h => (A h).comp (T h)

def corrected (K : ℕ) (A : Map F Y) : Map F Y :=
  after A (correction K (pair A A))

structure Graph (P : ℝ → Y →ₗ.[ℂ] Y) (A L : Map F Y) : Prop where
  acts : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, ∃ hx : A h x ∈ (P h).domain,
    P h ⟨_,hx⟩ = L h x

def Elliptic (K : ℕ) (A L : Map F Y) (B : Family (Operators F)) : Prop :=
  ∃ E R : ℝ, 0 ≤ E ∧ 0 ≤ R ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x y,
    ‖L h x - A h y‖ ≤ E * (‖adjoint (A h) (L h x - A h y)‖ +
      ‖x - B h x‖ + ‖y - B h y‖) + R * h^K * (‖x‖+‖y‖)

variable {A L : Map F Y} {X Z B : Family (Operators F)}

theorem gram_self (A : Map F Y) : IsSelfAdjoint (pair A A) := by
  funext h
  change adjoint ((adjoint (A h)).comp (A h)) = _
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem bounded_of_gram (hA : Remainder 0 (pair A A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖A h‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := hA
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hc] with h hh
  rw [pair,ContinuousLinearMap.norm_adjoint_comp_self,pow_zero,mul_one] at hh
  nlinarith [sq_nonneg (‖A h‖-1)]

theorem corrected_bound (hA : Remainder 0 (pair A A)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖corrected K A h‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := bounded_of_gram hA
  have hn : Remainder 0 (correction K (pair A A)) := bounded_eval hA _
  obtain ⟨D,hD,hd⟩ := hn
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hc,hd] with h hh hh'
  rw [pow_zero,mul_one] at hh'
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hh hh' (norm_nonneg _) hC)

omit [CompleteSpace F] in
theorem application {T : Operators F} {C : ℝ} (ht : ‖T‖ ≤ C) (x : F) :
    ‖T x‖ ≤ C * ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem Elliptic.estimate (he : Elliptic K A L B)
    (hx : Remainder 0 X) (hz : Remainder 0 Z)
    (hx' : Remainder K ((1-B)*X)) (hz' : Remainder K ((1-B)*Z))
    (hr : Remainder K (pair A L*X - pair A A*Z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x,
      ‖L h (X h x) - A h (Z h x)‖ ≤ C*h^K*‖x‖ := by
  obtain ⟨E,R,hE,hR,he⟩ := he
  obtain ⟨U,hU,hx⟩ := hx
  obtain ⟨V,hV,hz⟩ := hz
  obtain ⟨u,hu,hx'⟩ := hx'
  obtain ⟨v,hv,hz'⟩ := hz'
  obtain ⟨r,hrr,hr⟩ := hr
  refine ⟨E*(r+u+v)+R*(U+V),by positivity,?_⟩
  filter_upwards [he,hx,hz,hx',hz',hr,self_mem_nhdsWithin] with h he hX hZ hX' hZ' hR' (hp : 0 < h)
  intro x
  rw [pow_zero,mul_one] at hX hZ
  have a : ‖X h x - B h (X h x)‖ ≤ u*h^K*‖x‖ := application hX' x
  have b : ‖Z h x - B h (Z h x)‖ ≤ v*h^K*‖x‖ := application hZ' x
  have c : ‖adjoint (A h) (L h (X h x) - A h (Z h x))‖ ≤ r*h^K*‖x‖ := by
    rw [map_sub]
    exact application hR' x
  refine (he _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add c a) b) hE)
    (mul_le_mul_of_nonneg_left (add_le_add (application hX x) (application hZ x))
      (show 0 ≤ R*h^K by positivity))).trans ?_
  exact le_of_eq (by ring)

end BerryTabor.Polar
