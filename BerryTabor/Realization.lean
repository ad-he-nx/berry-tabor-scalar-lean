module

public import BerryTabor.Column
public import BerryTabor.MatchingGram

@[expose] public section


/-!
# Transfer out of a chart representation

The Egorov estimate compares the original physical operator with the
original model operator. It is required only on the microlocalized
vectors obtained by applying a fixed finite product of exponentials.
It has no spectral spacing or small-divisor premise.
-/
noncomputable section
namespace BerryTabor.Symbol
open Filter Set Topology
open scoped Classical

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Nontrivial F] {d : ℕ} {V : PhaseBand} {r : Profile}

abbrev Operators (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  F →L[ℂ] F

abbrev order (d : ℕ) := 3*d+4
abbrev weight (d : ℕ) := ((d+2)+3) * order d + ((d+2)+1)

/-- Chart-side quantization data, specified on the original (untrimmed) grid. -/
structure Model (G : ChartModel d V r) (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  C : Calculus (Operators F) (Modes G.J G.E G.L) (order d)
  rules : WeylRules C (G.H 0) G.charts.ω
  rapid : Rapid C
  P : Family (Operators F)
  op : P ∈ C.ops
  sa : ∀ h, IsSelfAdjoint (P h)
  first : C.c 0 P = principal (G.H 0) G.L
  e : ∀ h, (G.grid h).Label → G.L → F
  norm : ∀ h i k, ‖e h i k‖ ≤ 1
  smooth : ∀ Q ∈ C.ops, ∀ j, Continuous
    (fun z : ℝ × G.E => energy C Q z.1 j z.2)
  weyl : ∀ Q ∈ C.ops, (∀ h, IsSelfAdjoint (Q h)) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h,
      ∀ i : (G.grid h).Label,
       let p := G.charts.atlas G.L G.θ G.H h hh
       let x := p.action i
       let j := p.chart i
       ‖Q h (e h i 0) - ((energy C Q h j x : ℂ) • e h i 0 +
         ∑' k, column C Q h j x k • e h i k)‖ ≤ B * h^(order d)

variable {G : ChartModel d V r} (M : Model G F)


/-- Estimates for the chart map and a full spectral representation of
the original operator, before any deletion. -/
structure ChartMap (S : SpectralBand) (W : Family (Operators F))
    (h B R Z : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  P : E →ₗ.[ℂ] E
  selfAdjoint : IsSelfAdjoint P
  basis : HilbertBasis S.K ℂ E
  dom : ∀ k, basis k ∈ P.domain
  eigen : ∀ k, P ⟨basis k, dom k⟩ = (S.energy k : ℂ) • basis k
  U : F →L[ℂ] E
  bound : ‖U‖ ≤ B
  range : ∀ i, U (W h (M.e h i 0)) ∈ P.domain
  gram : ∀ i j, ‖(if i = j then 1 else 0 : ℂ) -
    inner ℂ (U (W h (M.e h i 0))) (U (W h (M.e h j 0)))‖ ≤ Z * h^(d+1)
  egorov : ∀ i, ‖P ⟨_,range i⟩ - U (M.P h (W h (M.e h i 0)))‖ ≤ R * h^(order d)

attribute [instance] ChartMap.normed ChartMap.ip ChartMap.complete

def Egorov (S : ℝ → SpectralBand) : Prop :=
  ∀ W, Word M.C W → ∃ B R Z : ℝ, 0 ≤ B ∧ 0 ≤ Z ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (ChartMap M (S h) W h B R Z)

namespace ChartMap
variable {M} {S : SpectralBand} {W : Family (Operators F)} {h B R Z : ℝ}
    (T : ChartMap M S W h B R Z)

def v (i : (G.grid h).Label) : T.P.domain := ⟨_,T.range i⟩

def transfer : F →ₗ[ℂ] T.E := (T.U.comp (W h)).toLinearMap

theorem bounded (hw : Word M.C W) (y : F) :
    ‖T.transfer y‖ ≤ B * ‖y‖ := by
  have hn := CStarRing.norm_of_mem_unitary (hw.unit h)
  apply (T.U.le_opNorm _).trans
  refine mul_le_mul T.bound ?_ (norm_nonneg _) ((norm_nonneg _).trans T.bound)
  exact ((W h).le_opNorm _).trans_eq (by rw [hn,one_mul])

theorem remainder (hw : Word M.C W) (i : (G.grid h).Label)
    (y : F) {D : ℝ}
    (hy : ‖twist W M.P h (M.e h i 0) - y‖ ≤ D * h^(order d)) :
    ‖T.P (T.v i) - T.transfer y‖ ≤ (R+B*D) * h^(order d) := by
  have he : T.P (T.v i) - T.transfer y =
      (T.P (T.v i) - T.U (M.P h (W h (M.e h i 0)))) +
      T.transfer (twist W M.P h (M.e h i 0) - y) := by
    have hh := DFunLike.congr_fun (hw.intertwine M.P h) (M.e h i 0)
    rw [map_sub]
    change M.P h (W h (M.e h i 0)) = W h (twist W M.P h (M.e h i 0)) at hh
    rw [hh]
    unfold transfer
    simp
  rw [he,add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (T.egorov i) ((T.bounded hw _).trans
    (mul_le_mul_of_nonneg_left hy ((norm_nonneg _).trans T.bound))))

end ChartMap
end BerryTabor.Symbol
