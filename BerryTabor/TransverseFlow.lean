module

public import BerryTabor.TransverseExpansion
public import BerryTabor.StationaryFamilyFlow

@[expose] public section


/-!
# Smooth extension of the normalized moving stationary integral

At every positive h the formula is an equality. At h = 0 its value is
the original amplitude multiplied by the transverse Jacobian.
-/
noncomputable section
namespace BerryTabor.Morse.Joint
open Set Stationary Topology
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ} (c : Joint f) {a : P × E m → ℂ}

theorem exact_value (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) {p : P} (hp : p ∈ c.base) {h : ℝ} (hh : 0 < h) :
    wave (slice f p) (slice a p) h / prefactor (width c.q h) =
      evolve c.q (c.amplitudes ha hs hd p) h := by
  have hn (i) : c.q i ≠ 0 := by rcases c.signs i with hi|hi <;> rw [hi] <;> norm_num
  rw [(c.chart hp).change (c.slice_support hs hp)]
  simp_rw [← c.agrees hp]
  exact integral_eq_evolve hn hh.ne' (c.amplitudes ha hs hd p)

theorem smooth_extension [FiniteDimensional ℝ P] (τ : P →L[ℝ] ℝ)
    (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain) (hd : ContDiff ℝ ∞ a) :
    ∃ b : P → ℂ, ContDiff ℝ ∞ b ∧
      (∀ p ∈ c.base, τ p = 0 → b p = c.density (p,0) • a (p,0)) ∧
      ∀ p ∈ c.base, 0 < τ p →
        wave (slice f p) (slice a p) (τ p) / prefactor (width c.q (τ p)) = b p := by
  let A : Stationary.Family P m := {
    a := c.pull a
    smooth := c.smooth_pull ha hs hd
    K := Prod.snd '' tsupport (c.pull a)
    compact := (c.compact_pull ha hs).image continuous_snd
    support := fun p x hx => image_eq_zero_of_notMem_tsupport
      (fun he => hx ⟨(p,x),he,rfl⟩) }
  refine ⟨fun p => evolve c.q (c.amplitudes ha hs hd p) (τ p),?_,?_,
    fun _ hp hh => c.exact_value ha hs hd hp hh⟩
  · exact A.smooth_value c.q τ
  intro p hp ht
  dsimp only
  rw [ht,flow_zero,← jet_zero c.q]
  exact Canonical.PhaseBridge.leading c ha hs hd hp

end BerryTabor.Morse.Joint
