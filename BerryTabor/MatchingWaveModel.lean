module

public import BerryTabor.MatchingWaveColumn
public import BerryTabor.MatchingWaveStar
public import BerryTabor.Realization

@[expose] public section


/-!
# The concrete Fourier model on a finite family of action charts

The shifted label n in chart j is the vector indexed by (j,n).
The k-th Fourier term is indexed by (j,n+k). The positive shift in
the action h(n+θ) is the same in the model and in Weyl quantization.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Symbol Filter Topology
open scoped ContDiff

variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)

/-- Distinct labels of the original sampled grid are distinct Fourier
basis vectors, even when energies on different charts coincide. -/
def vector (h : ℝ) (i : (G.grid h).Label) (k : G.L) : F G.J G.L :=
  e i.1 (i.2.val + k)

@[simp] theorem vector_zero (h : ℝ) (i : (G.grid h).Label) :
    vector G h i 0 = e i.1 i.2.val := by rw [vector,add_zero]

@[simp] theorem vector_norm (h : ℝ) (i : (G.grid h).Label) (k : G.L) :
    ‖vector G h i k‖ = 1 := e_norm _ _

theorem vector_orthonormal (h : ℝ) :
    Orthonormal ℂ (fun i : (G.grid h).Label => vector G h i 0) := by
  simp only [vector_zero]
  let ι : (G.grid h).Label → G.J × G.L := fun i => (i.1,i.2.val)
  have he : Function.Injective ι := by
    rintro ⟨j,n⟩ ⟨k,m⟩ h
    obtain ⟨rfl,hval⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk j) (Subtype.ext hval)
  exact (basis G.J G.L).orthonormal.comp ι he

variable (C : Calculus (Op G.J G.L) (Modes G.J G.E G.L) (order d))
    (hC : ∀ Q ∈ C.ops, Represents G.θ (order d) Q (fun i => C.c i Q))

include hC in
theorem rapid : Rapid C := by
  intro Q hQ n
  choose B hB hb using fun i => ((hC Q hQ).nice i).bound n
  exact ⟨B,hB,fun i _ => hb i⟩

include hC in
theorem energy_smooth (Q : Family (Op G.J G.L)) (hQ : Q ∈ C.ops) (j : G.J) :
    ContDiff ℝ ∞ (fun z : ℝ × G.E => energy C Q z.1 j z.2) := by
  unfold energy
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_fst.pow i).mul
    (Complex.reCLM.contDiff.comp (((((hC Q hQ).nice i).good 0).smooth j).comp contDiff_snd))

def model (rules : WeylRules C (G.H 0) G.charts.ω)
    (P : Family (Op G.J G.L)) (op : P ∈ C.ops) (sa : ∀ h, IsSelfAdjoint (P h))
    (first : C.c 0 P = principal (G.H 0) G.L) : Model G (F G.J G.L) where
  C := C
  rules := rules
  rapid := rapid G C hC
  P := P
  op := op
  sa := sa
  first := first
  e := vector G
  norm h i k := (vector_norm G h i k).le
  smooth Q hQ j := (energy_smooth G C hC Q hQ j).continuous
  weyl := by
    intro Q hQ hsa
    have hp := hC Q hQ
    obtain ⟨B,hB,hb⟩ := hp.column_bound C (fun _ => rfl) (hp.real hsa)
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with h hh
    intro _ i
    dsimp only
    rw [vector_zero]
    exact hh i.1 i.2.val

end BerryTabor.Toroidal
