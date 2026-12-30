module

public import BerryTabor.MatchingWaveRepeat
public import BerryTabor.MatchingWaveFinite
public import BerryTabor.Microlocal

@[expose] public section


/-!
# Disjoint cells of a single torus

A shared flat shift makes the output frequency label independent of
the choice of cell. Disjointness guarantees that the retained inputs
are orthonormal. The normalized operator is independent of the cell
decomposition because its coefficients are repeated verbatim.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Symbol Filter Topology Set
open scoped ContDiff

variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)

/-- A single copy of each physical frequency, with no chart factor. -/
def cellVector (h : ℝ) (i : (G.grid h).Label) (k : G.L) : F Unit G.L :=
  e () (i.2.val + k)

@[simp] theorem cellVector_zero (h : ℝ) (i : (G.grid h).Label) :
    cellVector G h i 0 = e () i.2.val := by rw [cellVector,add_zero]

theorem cellVector_orthonormal {θ : ℝ → Unit → G.E}
    (ht : G.θ = fun h _ => θ h ())
    (hd : Pairwise fun i j => Disjoint (G.charts.region i) (G.charts.region j)) (h : ℝ) :
    Orthonormal ℂ (fun i : (G.grid h).Label => cellVector G h i 0) := by
  classical
  have hm (i : (G.grid h).Label) :
      Matching.site G.L h (θ h ()) i.2.val ∈ G.charts.region i.1 := by
    have hu : G.θ h i.1 = θ h () := congrFun (congrFun ht h) i.1
    rw [← hu]
    have hi := i.2.property
    unfold Matching.grid at hi
    split_ifs at hi with hf
    · exact hf.mem_toFinset.mp hi
    · simp at hi
  simp only [cellVector_zero]
  let ι : (G.grid h).Label → Unit × G.L := fun i => ((),i.2.val)
  have he : Function.Injective ι := by
    intro i j hij
    have hn : i.2.val = j.2.val := (Prod.mk.inj hij).2
    have ha : i.1 = j.1 := by
      by_contra hu
      exact disjoint_left.mp (hd hu) (hm i) (hn.symm ▸ hm j)
    rcases i with ⟨i,n⟩
    rcases j with ⟨j,m⟩
    change i = j at ha
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hn)
  exact (basis Unit G.L).orthonormal.comp ι he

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
  choose B hB hb using fun i => ((hC Q hQ).nice i).bound n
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

end BerryTabor.Toroidal
