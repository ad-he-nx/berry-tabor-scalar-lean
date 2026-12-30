module

public import BerryTabor.SectorRank

@[expose] public section


/-! # Reparametrizing sector spectra without altering multiplicities -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


variable {P : ℝ → Point d → ℝ} {K : Set (Point d)} {u : ℝ → Point d} {r : Label d}
    {Y : ℝ → Spectrum}

def Readout (N : ℕ) [NeZero N] (r : Label d) (P : ℝ → Point d → ℝ) (u : ℝ → Point d)
    (a b : ℝ) (Y : ℝ → Spectrum) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, (∀ i, (Y h).level i ∈ Icc a b) ∧ ∀ e ∈ Icc a b,
    (Y h).multiplicity e =
      Module.finrank ℂ ↥(eigenspace (quantum (P h) (u h) h) e ⊓ space N r)

def slow {E : Type*} (N : ℕ) (u : ℝ → E) := fun t => u (t * (N:ℝ)⁻¹)

theorem eventually_slow {p : ℝ → Prop} (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), p h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), p (h * (N:ℝ)⁻¹) :=
  (scale_to_zero (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))).eventually hp


theorem scale_up {E : Type*} (P : ℝ → E) (h : ℝ) :
    slow N P (h*N) = P h := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [slow,mul_inv_cancel_right₀ hn]

def adjusted (N : ℕ) (u : ℝ → Point d) (r : Label d) :=
  fun t => twist N (slow N u t) r

theorem read_scaled (hD : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (P h ⁻¹' Icc a b))
    (hY : Readout N r P u a b Y) :
    Moving.Readout (slow N P) (adjusted N u r) a b (slow N Y) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  filter_upwards [eventually_slow (N := N) (hY.and (hD.and self_mem_nhdsWithin))]
    with t ht
  refine ⟨ht.1.1,fun e he => ?_⟩
  refine (ht.1.2 e he).trans ?_
  have h := rank (N := N) (slow N P t) (slow N u t) r ht.2.2 ht.2.1 he
  rw [inv_mul_cancel_right₀ hn] at h
  exact h


theorem scale_read (hD : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (P h ⁻¹' Icc a b))
    (hY : Moving.Readout (slow N P) (adjusted N u r) a b Y) :
    Readout N r P u a b (fun h => Y (h*N)) := by
  filter_upwards [hD,self_mem_nhdsWithin,
    (scale_to_zero (Nat.cast_pos.mpr (NeZero.pos N))).eventually hY] with h hh hp ht
  refine ⟨ht.1,fun e he => ?_⟩
  have he' : (Y (h*N)).multiplicity e =
      Module.finrank ℂ (eigenspace
        (quantum (slow N P (h*N)) (twist N (slow N u (h*N)) r) (h*N)) e) := ht.2 e he
  rw [scale_up,scale_up] at he'
  exact he'.trans (rank (N := N) (P h) (u h) r hp hh he).symm

end BerryTabor.Sector
