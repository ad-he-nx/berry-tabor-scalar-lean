module

public import BerryTabor.MorsePullback
public import BerryTabor.MorseStationary

@[expose] public section


/-! # Local stationary phase uniform in smooth parameters -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

namespace Joint
variable (c : Joint f) {a : P × E m → ℂ}

theorem agrees {p : P} (hp : p ∈ c.base) (x : E m) :
    c.pull a (p,x) = (c.chart hp).pull (slice a p) x := by
  by_cases hx : (p,x) ∈ c.D
  · have hy : x ∈ (c.chart hp).D := hx
    have hu : (p,x) ∈ c.core := ⟨hx,hp⟩
    rw [pull,indicator_of_mem hu,Chart.pull,indicator_of_mem hy,density,
      c.transverse_eq hp hx,Chart.density]
    change _ = _ • a (p,(c.e.symm (p,x)).2)
    rw [unpair_inv c.e c.first _ (c.target hx)]
  have hu : (p,x) ∉ c.core := fun h => hx h.1
  have hy : x ∉ (c.chart hp).D := hx
  rw [pull,indicator_of_notMem hu,Chart.pull,indicator_of_notMem hy]

def amplitudes (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) : P → Amp m :=
  bundled (c.compact_pull ha hs) (c.smooth_pull ha hs hd)

theorem compact (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) :
    ∃ S : Set (Amp m), IsCompact S ∧ ∀ p : P, c.amplitudes ha hs hd p ∈ S :=
  compact_range _ _

theorem stationary (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ c.base, ∀ h : ℝ, 0 < h →
      ‖wave (slice f p) (slice a p) h / prefactor (width c.q h) -
        series c.q (c.amplitudes ha hs hd p) k h‖ ≤ B * h^k := by
  obtain ⟨S,hS,hb⟩ := c.compact ha hs hd
  have hn (i) : c.q i ≠ 0 := by rcases c.signs i with hi|hi <;> rw [hi] <;> norm_num
  obtain ⟨B,hB,he⟩ := uniform c.q hn k hS
  refine ⟨B,hB,fun p hp h hh => ?_⟩
  rw [(c.chart hp).change (c.slice_support hs hp)]
  simp_rw [← c.agrees hp]
  exact he _ (hb p) h hh

end Joint
end BerryTabor.Morse
