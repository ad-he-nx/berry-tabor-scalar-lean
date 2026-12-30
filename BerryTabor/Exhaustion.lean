module

public import BerryTabor.Density
public import BerryTabor.IntervalTests

@[expose] public section


/-!
# Exhaustion by regular rectangles and an almost-sure limit

The choices of finite chart family, resonance threshold and target
precision may all depend on the sampled Hamiltonian. Only the family
of candidates for the probabilistic argument needs to be countable.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

/-- Acceptance conditions for one finite chart family. -/
structure Covers (B : Band) (a b : ℝ) (d : ℕ) (X : ℝ → Spectrum)
    (r : Profile) (S : ℝ → SpectralBand) (δ : ℝ) : Prop where
  dominated : ∀ᵐ e ∂volume.restrict (Icc a b), r.r e ≤ B.ρ e
  coverage : B.mass - r.volumeOn a b ≤ δ
  sites : Nonempty (SiteData d X S B.mass δ)

variable {a b : ℝ} {B : Band} {d : ℕ} {S : ℝ → SpectralBand}

/-- Deterministic transfer from local laws and quasimodes, with the
unfolded Weyl mass of the full spectrum as normalization. -/
theorem poisson_of_charts (hd : 0 < d) (P : Physical B a b)
    (hW : Weyl d (fun h => (S h).read) B.mass)
    (hchart : ∀ δ : ℝ, 0 < δ → ∃ X r, RationalLaw d X r ∧ Covers B a b d X r S δ) :
    PoissonLimit B d (fun h => (S h).read) := by
  refine poissonLimit_of_approximations B hd hW.bounded fun p t ht => ?_
  have hK := mul_nonneg (inv_nonneg.mpr B.mass_pos.le) p.mass_nonneg
  let δ := t / (5 + B.mass⁻¹ * p.mass)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (5 + B.mass⁻¹ * p.mass) = t := div_mul_cancel₀ _ (by positivity)
  obtain ⟨X,r,hL,hC⟩ := hchart δ hδ
  obtain ⟨q⟩ := hC.sites
  obtain ⟨m,hm⟩ := q.couplings hδ hW
  refine ⟨X,m,mixture B a b p r,?_, P.model hL q.count.bounded p, ?_⟩
  · filter_upwards [hm] with h hh
    exact ⟨hh.1, hh.2.trans (by nlinarith)⟩
  · exact (P.mixture_error p hC.dominated).trans
      ((mul_le_mul_of_nonneg_left hC.coverage hK).trans (by linarith))


/-- A fixed list of chart families and their domains of regularity. -/
structure Candidates (Ω : Type*) where
  good : ℕ → Ω → Prop
  X : ℕ → Ω → ℝ → Spectrum
  r : ℕ → Ω → Profile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Candidates.Trials (D : Candidates Ω) (μ : Measure Ω) (d : ℕ) : Prop :=
  ∀ k (l u : ℚ) (hlu : l < u) (p : Test), Trial μ (D.good k) d (D.X k) (D.r k) p
    (show (l:ℝ) < u by exact_mod_cast hlu)

def Candidates.Exhausts (D : Candidates Ω) (d : ℕ) (ω : Ω)
    (B : Band) (a b : ℝ) (S : ℝ → SpectralBand) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k, D.good k ω ∧ Covers B a b d (D.X k ω) (D.r k ω) S δ

theorem Candidates.ae_transfer (D : Candidates Ω) (hd : 0 < d)
    (ht : D.Trials μ d) :
    ∀ᵐ ω ∂μ, ∀ (B : Band) (a b : ℝ) (S : ℝ → SpectralBand),
      Physical B a b → Weyl d (fun h => (S h).read) B.mass →
      D.Exhausts d ω B a b S → PoissonLimit B d (fun h => (S h).read) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k, D.good k ω ∧ BoundedMass d (D.X k ω) →
      RationalLaw d (D.X k ω) (D.r k ω) := by
    refine ae_all_iff.mpr fun k => ae_rational_law
      (.of_forall fun _ h => h.2) (fun l u hlu p => ?_)
    obtain ⟨M, stat, hc, he⟩ := ht k l u hlu p
    exact ⟨M, stat, hc, he.mono fun _ hh hg => hh hg.1⟩
  filter_upwards [hall] with ω hω
  intro B a b S P hw hx
  refine poisson_of_charts hd P hw fun δ hδ => ?_
  obtain ⟨k,hk,hc⟩ := hx δ hδ
  obtain ⟨q⟩ := hc.sites
  exact ⟨_, _, hω k ⟨hk,q.count.bounded⟩, hc⟩

end BerryTabor
