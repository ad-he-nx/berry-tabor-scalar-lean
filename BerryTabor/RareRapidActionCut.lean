module

public import BerryTabor.RareRapidLocalize
public import BerryTabor.RareRapidModel
public import BerryTabor.ConcentrationWeylQuant

@[expose] public section


/-!
# The comparison cutoff is a smooth diagonal Fourier multiplier

A real compact action symbol χ is one on each closed cell. The
multiplier on the original basis is exactly 1 − (1 − χ)^K at the
shifted lattice actions. This gives Egorov on every unitary word from
a single operator comparison on that cutoff.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {L : Submodule ℤ E} (θ : ℝ → J → E)
    {χ : J → E → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (χ j)) (hc : ∀ j, HasCompactSupport (χ j))

def diagonal (χ : J → E → ℝ) : Family (Op J L) :=
  fun h => quant θ h (Symbol.principal χ L)

def actionCut (K : ℕ) (χ : J → E → ℝ) : Family (Op J L) :=
  plateau K (diagonal θ χ)

include hs hc in
theorem actionCut_apply (K : ℕ) (h : ℝ) (j : J) (n : L) :
    let x := h • ((n:E) + θ h j)
    actionCut θ K χ h (e j n) = ((1-(1-χ j x)^K : ℝ) : ℂ) • e j n := by
  let x := h • ((n:E) + θ h j)
  let D : Op J L := diagonal θ χ h
  have hd : D (e j n) = (χ j x : ℂ) • e j n :=
    Weyl.principal_diag θ (Nice.principal L hs hc) h j n
  have he (m : ℕ) : ((1 - D)^m) (e j n) = (1-(χ j x:ℂ))^m • e j n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,sub_apply,one_apply_eq_self,hd,
        ← one_smul ℂ (e j n),smul_smul,mul_one,← sub_smul,smul_smul,pow_succ,one_smul]
  change ((1 - (1-D)^K) : Op J L) (e j n) = ((1-(1-χ j x)^K : ℝ):ℂ) • e j n
  rw [sub_apply,one_apply_eq_self,he]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,sub_smul,one_smul]

include hs hc in
theorem diagonal_mem [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]
    (K : ℕ) : diagonal θ χ ∈ (calculus (L := L) θ K).ops := by
  have hn := Nice.principal L hs hc
  have ht := basic_rep θ K 0 hn.rapidModes (Uniform.of_nice hn)
  have he : basic θ 0 (Symbol.principal χ L) = diagonal θ χ := by
    funext h
    simp [diagonal,basic,liftPower]
  rw [he] at ht
  exact ⟨_,ht⟩

section

variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)
    (R : WeylRules (calculus (L := G.L) G.θ (order d)) (G.H 0) G.charts.ω)
    (P : Family (Op G.J G.L)) (op : P ∈ (calculus G.θ (order d)).ops)
    (sa : ∀ h, IsSelfAdjoint (P h))
    (first : (calculus G.θ (order d)).c 0 P = principal (G.H 0) G.L)
    {S : ℝ → SpectralBand}

theorem cutoff_egorov {u : G.J → G.E → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (u j))
    (hk : ∀ j, HasCompactSupport (u j)) (he : ∀ j x, x ∈ G.charts.region j → u j x = 1)
    (ht : CutoffComparison d S P (actionCut G.θ (order d) u)) :
    Egorov (model G (calculus G.θ (order d))
      (fun _ hx => certificate (θ := G.θ) (L := G.L) (K := order d) hx) R P op sa first) S := by
  refine Model.egorov_of_cutoff _ (diagonal G.θ u) (multiplicative G.θ (order d))
    (fun _ hx => (certificate (θ := G.θ) (L := G.L) (K := order d) hx).bounded)
    (vector_orthonormal G) (diagonal_mem G.θ hu hk (order d)) ?_ ht
  intro h hh i
  change quant G.θ h (Symbol.principal u G.L) (vector G h i 0) = vector G h i 0
  erw [vector_zero,Weyl.principal_diag G.θ (Nice.principal G.L hu hk),
    he _ _ (G.charts.action_mem G.L G.θ G.H hh i),Complex.ofReal_one,one_smul]

end
end BerryTabor.Toroidal.RapidModes
