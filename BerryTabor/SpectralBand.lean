module

public import BerryTabor.MatchingOperator
public import BerryTabor.Transfer

@[expose] public section


/-!
# From a full eigenbasis to a band-limited coupling

The spectral theorem input is expressed on the whole Hilbert space. The
subtype of labels in the band need not span the quasimodes exactly.
-/

noncomputable section
namespace BerryTabor
open Filter Set MeasureTheory
open scoped Topology

/-- An enumeration of the spectrum with a finite readout window. -/
structure SpectralBand where
  K : Type
  energy : K → ℝ
  J : Set ℝ
  labels : Finset K
  mem : ∀ k, k ∈ labels ↔ energy k ∈ J

def SpectralBand.read (S : SpectralBand) : Spectrum :=
  ⟨↥S.labels, inferInstance, fun k => S.energy k.val⟩

/-- Analytic data for the retained quasimodes at one scale. -/
def CertifiedSites (X : Spectrum) (Y : SpectralBand) (s : Finset X.Label)
    (radius err : ℝ) : Prop :=
  (∀ i ∈ s, ∀ y, |X.level i - y| ≤ radius → y ∈ Y.J) ∧
  Nonempty (Matching.Quasimodes (fun i : ↥s => X.level i.val) Y.energy radius err)

lemma CertifiedSites.couple {X : Spectrum} {Y : SpectralBand} {s : Finset X.Label}
    {radius err : ℝ} (q : CertifiedSites X Y s radius err) (hr : 0 < radius)
    (hsmall : Real.sqrt (s.card : ℝ) * err < 1 / 2 * radius) :
    ∃ m : Coupling X Y.read, m.Close radius ∧ m.size = s.card := by
  obtain ⟨hin, ⟨quasi⟩⟩ := q
  obtain ⟨f, hf⟩ := quasi.matching hr (by simpa using hsmall)
  have he : ∀ i, f i ∈ Y.labels :=
    fun i => (Y.mem _).mpr (hin i.val i.property _ (hf i))
  let g : ↥s ↪ ↥Y.labels :=
    ⟨fun i => ⟨f i, he i⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  let m : Coupling X Y.read :=
    ⟨↥s, inferInstance, ⟨Subtype.val, Subtype.val_injective⟩, g⟩
  exact ⟨m, hf, by simp [m, Coupling.size]⟩

def Weyl (d : ℕ) (Y : ℝ → Spectrum) (V : ℝ) : Prop :=
  Tendsto (fun h => h^d * (Y h).size) (𝓝[>] (0 : ℝ)) (𝓝 V)

lemma Weyl.bounded {d : ℕ} {Y : ℝ → Spectrum} {V : ℝ} (h : Weyl d Y V) :
    BoundedMass d Y :=
  ⟨|V|+1, by positivity, (h.eventually (gt_mem_nhds
    (show V < |V|+1 by linarith [le_abs_self V]))).mono fun _ h' => le_of_lt h'⟩

/-- Inputs of the analytic part of the proof for one band approximation. -/
structure SiteData (d : ℕ) (X : ℝ → Spectrum) (S : ℝ → SpectralBand)
    (V δ : ℝ) where
  W : ℝ
  C : ℝ
  s : ∀ h, Finset (X h).Label
  count : Weyl d X W
  coverage : V - W ≤ δ
  loss : ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * ((X h).size - ((s h).card : ℝ)) ≤ δ
  cert : ∀ᶠ h : ℝ in 𝓝[>] 0, CertifiedSites (X h) (S h) (s h)
    (h^(d+1)) (C * h^(3*d+4))

def Coupling.empty (X Y : Spectrum) : Coupling X Y :=
  ⟨Empty, inferInstance, ⟨Empty.elim, fun i => nomatch i⟩, ⟨Empty.elim, fun i => nomatch i⟩⟩

theorem SiteData.couplings {d : ℕ} {X : ℝ → Spectrum} {S : ℝ → SpectralBand}
    {V δ : ℝ} (q : SiteData d X S V δ) (hδ : 0 < δ)
    (hW : Weyl d (fun h => (S h).read) V) :
    ∃ m : ∀ h, Coupling (X h) (S h).read,
      ∀ᶠ h : ℝ in 𝓝[>] 0, (m h).Close (h^(d+1)) ∧ h^d * (m h).defect ≤ 5*δ := by
  classical
  obtain ⟨M, _, hM⟩ := q.count.bounded
  have ha : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ m : Coupling (X h) (S h).read, m.Close (h^(d+1)) ∧ h^d * m.defect ≤ 5*δ := by
    filter_upwards [q.loss, q.cert, hM, Matching.eventually_matching_bound d M q.C,
      q.count.eventually (lt_mem_nhds (show q.W - δ < q.W by linarith)),
      hW.eventually (gt_mem_nhds (show V < V + δ by linarith)), self_mem_nhdsWithin]
      with h hl hc hmass hsmall hx hy hpos
    change 0 < h at hpos
    have hcard : ((q.s h).card : ℝ) ≤ (X h).size := by
      unfold Spectrum.size
      exact_mod_cast Finset.card_le_univ (q.s h)
    obtain ⟨m, hm, hs⟩ := hc.couple (by positivity)
      (hsmall _ ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans hmass))
    refine ⟨m, hm, ?_⟩
    change q.W - δ < h^d * (X h).size at hx
    change h^d * (S h).read.size < V + δ at hy
    rw [Coupling.defect, hs]
    linarith only [hx, hy, q.coverage, hl]
  let good := fun h (m : Coupling (X h) (S h).read) =>
    m.Close (h^(d+1)) ∧ h^d * m.defect ≤ 5*δ
  refine ⟨fun h => if ex : ∃ m, good h m then ex.choose else .empty _ _, ?_⟩
  filter_upwards [ha] with h hh
  change ∃ m, good h m at hh
  simp only [dite_eq_left hh]
  exact hh.choose_spec

end BerryTabor
