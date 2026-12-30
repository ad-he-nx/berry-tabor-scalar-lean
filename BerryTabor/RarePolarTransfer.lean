module

public import BerryTabor.RarePolarElliptic
public import BerryTabor.RarePolarRepresent

@[expose] public section


/-!
# Ellipticity under the torus Fourier transform

The principal graph calculus is required only on the physical
angle torus. The Fourier transform transports its range estimate,
without requiring a second graph calculus on sequences.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular
open ContinuousLinearMap (adjoint)

variable {F G Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {A L : Map G Y} {B : Family (Operators F)} {K : ℕ}

theorem adjoint_through (e : G ≃ₗᵢ[ℂ] F) (A : Map G Y) (h : ℝ) (w : Y) :
    adjoint (through e A h) w = e (adjoint (A h) w) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rhs; rw [← e.apply_symm_apply x]
  rw [e.inner_map_map,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem Elliptic.transfer (e : G ≃ₗᵢ[ℂ] F)
    (ht : Elliptic K A L (pullFamily e B)) :
    Elliptic K (through e A) (through e L) B := by
  obtain ⟨E,R,hE,hR,hh⟩ := ht
  refine ⟨E,R,hE,hR,?_⟩
  filter_upwards [hh] with h hh
  intro x y
  have he := hh (e.symm x) (e.symm y)
  rw [pullFamily,pulled_symm,pulled_symm,← map_sub,← map_sub,
    e.symm.norm_map,e.symm.norm_map,e.symm.norm_map,e.symm.norm_map] at he
  rw [adjoint_through,e.norm_map]
  exact he

omit [CompleteSpace F] [CompleteSpace G] [CompleteSpace Y] in
theorem small.of_through (e : G ≃ₗᵢ[ℂ] F) (h : small K (through e A)) :
    small K A := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with t ht
  have he : A t = (through e A t).comp (identify e) := by
    apply ContinuousLinearMap.ext
    intro x
    change A t x = A t (e.symm (e x))
    rw [e.symm_apply_apply]
  rw [he]
  exact (comp_identify_le e.symm _).trans ht

variable {d : ℕ} {θ : Offset d} {s : Amplitudes d}
    {U : Map (Angular.Physical d) Y}

theorem Matrices.bound (ht : Matrices K θ (pair U U) s)
    (hs : ∀ i < K, Regular (s i)) : small 0 U := by
  obtain ⟨C,hC,hc⟩ := bounded_of_gram (ht.rep hs).bounded
  exact small.of_through (torusUnitary d)
    ⟨C,hC,by simpa only [fourier,pow_zero,mul_one] using hc⟩

end BerryTabor.Polar
