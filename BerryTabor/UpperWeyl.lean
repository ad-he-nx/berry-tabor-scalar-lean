module

public import BerryTabor.Exhaustion

@[expose] public section


/-! # The Weyl lower bound follows from the same quasimodes used for the law -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}

def UpperWeyl (d : ℕ) (S : ℝ → SpectralBand) (v : ℝ) :=
  ∀ c > v, ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * (S h).read.size < c

theorem SiteData.lower {P : ℝ → Spectrum} {v δ : ℝ}
    (q : SiteData d P S v δ) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, v - 3*δ < h^d * (S h).read.size := by
  obtain ⟨M, _, hM⟩ := q.count.bounded
  filter_upwards [q.loss, q.cert, hM, Matching.eventually_matching_bound d M q.C,
    q.count.eventually (lt_mem_nhds (show q.W - δ < q.W by linarith)),
    self_mem_nhdsWithin]
    with h hl hc hmass hsmall hx hpos
  change 0 < h at hpos
  have hcard : ((q.s h).card : ℝ) ≤ (P h).size := by
    unfold Spectrum.size
    exact_mod_cast Finset.card_le_univ (q.s h)
  obtain ⟨m, _, hs⟩ := hc.couple (by positivity)
    (hsmall _ ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans hmass))
  change q.W - δ < h^d * (P h).size at hx
  have hu := m.size_le_right
  rw [hs] at hu
  linarith only [hx,q.coverage,hl,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ h^d)]

theorem UpperWeyl.exhaust {v : ℝ} (h : UpperWeyl d S v)
    (hx : ∀ δ : ℝ, 0 < δ → ∃ P, Nonempty (SiteData d P S v δ)) :
    Weyl d (fun h => (S h).read) v := by
  apply tendsto_order.mpr
  refine ⟨fun c hc => ?_,h⟩
  let δ := (v-c)/3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨P,⟨q⟩⟩ := hx δ hd
  filter_upwards [q.lower hd] with t ht
  change c < t^d * (S t).read.size
  exact lt_of_eq_of_lt (by unfold δ; ring : c = v - 3*δ) ht

theorem poisson_of_upper {B : Band} (hd : 0 < d) (P : Physical B a b)
    (hW : UpperWeyl d S B.mass)
    (hchart : ∀ δ : ℝ, 0 < δ → ∃ X r, RationalLaw d X r ∧ Covers B a b d X r S δ) :
    PoissonLimit B d (fun h => (S h).read) := by
  refine poisson_of_charts hd P (hW.exhaust ?_) hchart
  intro δ hδ
  obtain ⟨X,r,_,hc⟩ := hchart δ hδ
  exact ⟨X,hc.sites⟩

end BerryTabor
