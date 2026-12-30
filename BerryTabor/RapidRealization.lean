module

public import BerryTabor.RapidRule
public import BerryTabor.AtlasModel
public import BerryTabor.RareRapidCells

@[expose] public section


/-! # Exact chart realization for interacting Fourier modes on one torus -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff lp
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

variable {f : Point (n+2) → ℝ} {U : Set (Point (n+2))} {p : Recipe (n+2)}
    {θ : Offset (n+2)} {P : Family (Operator (n+2))} {S : ℝ → SpectralBand}

set_option maxHeartbeats 1400000 in
theorem Implements.realizes (hP : Implements p f θ P)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hr : ∀ᵐ x ∂volume.restrict U, Jets.Regular f x)
    (hp : V.Projects (domains U) (fun _ => f))
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Reads (P h) (S h))
    (B : Boxes V U f) [Nonempty (Fin B.m)] :
    ∃ G : B.Geometry, Nonempty (Selection.Realization G (fun _ => hf) hp
      (fun j => Batch.Moving.partial_nonzero (regular_domains hr j))
      (fun q _ => rule p q) S) := by
  obtain ⟨G,hg,hω⟩ := B.global hf hc
  let Z := G.model (fun _ => hf) hp
    (fun j => Batch.Moving.partial_nonzero (regular_domains hr j)) (fun h _ => θ h ())
  have hd : Pairwise fun i j : Fin B.m => Disjoint (G.charts.region i) (G.charts.region j) := by
    intro i j hij
    rw [G.region,G.region]
    exact (B.disjoint hij).preimage _
  let : Nonempty Z.J := inferInstanceAs (Nonempty (Fin B.m))
  let C := calculus (L := lattice (n+2)) θ (order (n+2))
  have hC : ∀ Q ∈ C.ops, Represents θ (order (n+2)) Q (fun i => C.c i Q) :=
    fun _ h => certificate h
  let M := repeatedModel Z C hC (weyl hf hc θ) hg hω rfl P hP.op hP.sa hP.principal_eq
  let : Nontrivial (F Unit Z.L) := ⟨e () (0 : Z.L), 0, fun he => by
    have hh := e_norm () (0 : Z.L)
    rw [he,norm_zero] at hh
    exact zero_ne_one hh⟩
  refine ⟨G,⟨fun h _ => θ h (), F Unit Z.L, M,
    repeated_egorov Z C hC (weyl hf hc θ) hg hω rfl P hP.op hP.sa hP.principal_eq hd hs,?_⟩⟩
  intro q hq
  refine Eventually.of_forall fun h i x _ => ?_
  exact (repeated_effective Z C hC (weyl hf hc θ) hg hω rfl P hP.op hP.sa hP.principal_eq
    hq h i x).trans (hP.local_rule hf hc hq h x)

end BerryTabor.Toroidal.RapidModes
