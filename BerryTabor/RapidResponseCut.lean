module

public import BerryTabor.RapidResponse

@[expose] public section


/-! # Countable localization of compactly supported angular rules -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open Compactification

variable {W : Set (Point (n+2))} {H : Batch.FunctionSpace d}


/-- A fixed germ-local smooth rule specifies the lower coefficients.
The compact action support of its output may depend on the input. -/
def Follows (p : Recipe d) (H : Batch.FunctionSpace d) (A : Lower d) :=
  ∀ i ∈ Finset.Ico 1 (order d), A.a i = p.val (lift H.val) i

variable {p : Recipe d} {A : Lower d}

lemma mask_radius (A : Lower d) :
    ∃ m : ℕ, ∀ i ∈ Finset.Ico 1 (order d), mask (lift (χ m)) (A.a i) = A.a i := by
  choose K hK hA using fun i => A.uniform i ()
  have hc : IsCompact (⋃ i ∈ Finset.Ico 1 (order d), K i) :=
    (Finset.Ico 1 (order d)).finite_toSet.isCompact_biUnion (fun i _ => hK i)
  have he := hc.image (coord d).continuous
  obtain ⟨R,hR⟩ := he.isBounded.subset_ball 0
  obtain ⟨m,hm⟩ := exists_nat_gt R
  refine ⟨m,fun i hi => ?_⟩
  funext j x k
  cases j
  by_cases hx : x ∈ K i
  · have hs : coord d x ∈ Metric.ball 0 R := hR ⟨x,mem_iUnion₂_of_mem hi hx,rfl⟩
    have hu : coord d x ∈ Metric.closedBall 0 (χ (d := d) m).rIn :=
      (Metric.mem_ball.mp hs).le.trans (show R ≤ m+1/2 by linarith)
    simp [mask,lift,(χ m).one_of_mem_closedBall hu]
  simp [mask,hA i k x hx]


lemma Follows.agree (hp : Follows p H A) {m r : ℕ} (c : ℕ)
    (hm : ∀ i ∈ Finset.Ico 1 (order d), mask (lift (χ m)) (A.a i) = A.a i)
    (hr : tsupport (χ (d := d) m) ⊆ Metric.ball 0 r) :
    (response p c m).val (lift (cut c r H).val) =
      A.recipe.val (lift (cut c r H).val) := by
  funext i
  simp only [response,Lower.recipe]
  split_ifs with h h' <;> try rfl
  have hi := Finset.mem_Ico.mpr (show 1 ≤ i ∧ i < order d from ⟨by omega,h'⟩)
  refine Eq.trans ?_ (hm i hi)
  rw [hp i hi]
  funext j x k
  by_cases hx : coord d x ∈ tsupport (χ (d := d) m)
  · have he : raise c (lift (cut c r H).val) j =ᶠ[𝓝 x] lift H.val j := by
      filter_upwards [(coord d).continuous.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (hr hx))] with y hy
      change (cut c r H).val (coord d y) + c = H.val (coord d y)
      rw [cut_eq _ _ _ hy,sub_add_cancel]
    exact congrArg (lift (χ m) j x • ·) (((p.rule i).localModes k).germ he)
  simp [mask,lift,image_eq_zero_of_notMem_tsupport hx]

end BerryTabor.Toroidal.RapidModes
