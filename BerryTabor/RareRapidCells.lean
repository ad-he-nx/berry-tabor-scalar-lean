module

public import BerryTabor.RareRapidModel
public import BerryTabor.MatchingWaveCells

@[expose] public section


/-!
# Rapid angular symbols on disjoint cells of one physical torus

Cell labels embed into the single physical Fourier basis. The angles,
all symbols and the operator are shared across the cells.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol Filter Topology Set
open scoped ContDiff

variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)

variable [Nonempty G.J] {θ : ℝ → Unit → G.E} {H : Unit → G.E → ℝ}
    {freq : Unit → G.E → G.E}
    (C : Calculus (Op Unit G.L) (Modes Unit G.E G.L) (order d))
    (hC : ∀ Q ∈ C.ops, Represents θ (order d) Q (fun i => C.c i Q))
    (R : WeylRules C H freq)
    (hh : G.H 0 = fun _ => H ()) (hf : G.charts.ω = fun _ => freq ())
    (ht : G.θ = fun h _ => θ h ())

include hC in
theorem repeated_rapid : Rapid (repeated G.J C) := by
  intro Q hQ n
  choose B hB hb using fun i => ((hC Q hQ).nice i).raw_bound n
  exact ⟨B,hB,fun i _ _ => hb i ()⟩

omit [Nonempty G.J] in
include hC in
theorem global_energy_smooth (Q : Family (Op Unit G.L)) (hQ : Q ∈ C.ops) :
    ContDiff ℝ ∞ (fun z : ℝ × G.E => energy C Q z.1 () z.2) := by
  unfold energy
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_fst.pow i).mul
    (Complex.reCLM.contDiff.comp (((((hC Q hQ).nice i).good 0).smooth ()).comp contDiff_snd))

variable (P : Family (Op Unit G.L)) (op : P ∈ C.ops) (sa : ∀ h, IsSelfAdjoint (P h))
    (first : C.c 0 P = principal H G.L)

def repeatedModel : Model G (F Unit G.L) where
  C := repeated G.J C
  rules := repeatedRulesFor R hh hf
  rapid := repeated_rapid G C hC
  P := P
  op := op
  sa := sa
  first := by rw [hh]; exact repeated_principal G.J first
  e := cellVector G
  norm _ _ _ := (e_norm _ _).le
  smooth Q hQ _ := (global_energy_smooth G C hC Q hQ).continuous
  weyl := by
    intro Q hQ hsa
    have hp := hC Q hQ
    obtain ⟨B,hB,hb⟩ := hp.column_bound C (fun _ => rfl) (hp.real hsa)
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with h hh'
    intro hhpos i
    dsimp only
    rw [cellVector_zero]
    let p := G.charts.atlas G.L G.θ G.H h hhpos
    have he : p.action i = h • ((i.2.val:G.E) + θ h ()) := by
       change h • ((i.2.val:G.E) + G.θ h i.1) = _
       exact congrArg (fun z => h • ((i.2.val : G.E) + z)) (congrFun (congrFun ht h) i.1)
    rw [he]
    exact hh' () i.2.val

theorem repeated_egorov {S : ℝ → SpectralBand}
    (hd : Pairwise fun i j => Disjoint (G.charts.region i) (G.charts.region j))
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, Reads (P h) (S h)) :
    Egorov (repeatedModel G C hC R hh hf ht P op sa first) S :=
  Model.egorov_of_global (M := repeatedModel G C hC R hh hf ht P op sa first)
    (cellVector_orthonormal G ht hd) hb

theorem repeated_word (δ : ℝ) :
    (repeatedModel G C hC R hh hf ht P op sa first).word δ =
      R.steps P δ (d+2) (order d - 1) :=
  repeated_steps_for R hh hf P δ _ _

theorem repeated_effective {δ : ℝ} (hδ : 0 < δ) (h : ℝ) (j : G.J) (x : G.E) :
    ((repeatedModel G C hC R hh hf ht P op sa first).effective hδ).H h j x =
      energy C (twist (R.steps P δ (d+2) (order d - 1)) P) h () x := by
  let M := repeatedModel G C hC R hh hf ht P op sa first
  change energy C (twist (M.word δ) P) h () x = _
  rw [show M.word δ = _ from repeated_word G C hC R hh hf ht P op sa first δ]

end BerryTabor.Toroidal.RapidModes
