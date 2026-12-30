module

public import BerryTabor.WaveRealization
public import BerryTabor.ConcentrationWeylPolynomial

@[expose] public section


/-! # The Poisson limit for finite-mode torus operators with a prescribed expansion -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

variable {f : Point (n+2) → ℝ} {U : Set (Point (n+2))} {p : Recipe (n+2)}
    {θ : Offset (n+2)} {P : Family (Operator (n+2))} {S : ℝ → SpectralBand}

lemma enough_boxes (ho : IsOpen U) (hf : ContDiff ℝ ∞ f)
    (hr : ∀ᵐ x ∂volume.restrict U, Jets.Regular f x)
    (hp : V.Projects (domains U) (fun _ => f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Boxes V U f, Nonempty (Fin B.m) ∧ V.mass - B.density.volumeOn V.a V.b ≤ ε := by
  have ha (j) : IsOpen (domains U j) := by
    unfold domains
    split
    · exact ho
    · exact isOpen_empty
  obtain ⟨B,hB⟩ := select_regular ha (fun _ => hf) (regular_domains hr) hp
    (lt_min hε (half_pos V.positive))
  refine ⟨B,?_,hB.trans (min_le_left _ _)⟩
  by_contra! h
  have h₀ : B.density.volumeOn V.a V.b = 0 := by
    rw [B.volumeOn (fun _ => hf),Finset.sum_of_isEmpty]
  have h' := hB.trans (min_le_right _ _)
  have hh : 0 < V.mass := V.positive
  unfold PhaseBand.mass at *
  linarith

set_option maxHeartbeats 1300000 in
theorem Implements.conclusion (hP : Implements p f θ P)
    (ho : IsOpen U) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hr : ∀ᵐ x ∂volume.restrict U, Jets.Regular f x)
    (ht : ∀ q : ℚ, Batch.Moving.On U ((rule p q).symbol f))
    (hp : V.Projects (domains U) (fun _ => f))
    (hj : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Reads (P h) (S h))
    (hw : Weyl (n+2) (fun h => (S h).read) V.mass) :
    V.Conclusion (n+2) S := by
  have hd : 0 < n+2 := by omega
  have ha := hp.ac (fun _ => hf) (fun j => Batch.Moving.partial_nonzero (regular_domains hr j))
  let W := V.cumulative ha
  have hm : W.band.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom ha,V.top,add_sub_cancel_left]
  refine V.conclusion_of_weak ha (poisson_of_charts hd W.physical
    (hm.symm ▸ hw) ?_).weak
  intro ε hε
  obtain ⟨B,hne,hB⟩ := enough_boxes ho hf hr hp hε
  obtain ⟨G,⟨Z⟩⟩ := hP.realizes hf hc hr hp hs B
  let Y := G.model (fun _ => hf) hp
    (fun j => Batch.Moving.partial_nonzero (regular_domains hr j)) Z.θ
  obtain ⟨q,hq,hsmall⟩ := exists_rat_btwn (Y.threshold_pos hd hε)
  have he := ht q B.m B.L B.F B.pos B.rat B.disjoint B.subset
  have hn := Z.M.normal_forms hd hε hj Z.egorov hq hsmall
  refine ⟨_,B.density,Z.rational hq he,V.dominates ha Y.contained_volume,hm.symm ▸ hB,?_⟩
  rw [hm]
  exact (Z.M.effective hq).sites hd hε hn hB

end BerryTabor.Toroidal
