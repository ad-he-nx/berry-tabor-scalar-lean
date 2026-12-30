module

public import BerryTabor.RarePolarPatch

@[expose] public section


/-!
# Reality of the normalized symbol

Symmetry of the compressed operator is a consequence of the physical
graph identity and self-adjointness, even when both hold only eventually.
Uniqueness of rapid Weyl coefficients then identifies their Hermitian
parts without an additional symbol symmetry hypothesis.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal.RapidModes
open Toroidal (State Offset Operator)
open ContinuousLinearMap (adjoint)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : ℝ → Y →ₗ.[ℂ] Y} {A L : Map F Y} {d K : ℕ} {S : Set (Space d)}
    {p q : Series d} {θ : Offset d} {T : Family (Operator d)}

theorem Graph.self (h : Graph P A L) (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (P t)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (pair A L t) := by
  filter_upwards [h.acts,hp] with t hh ht
  have hs := LinearPMap.adjoint_isFormalAdjoint ht.dense_domain
  rw [show (P t).adjoint = P t from ht] at hs
  change adjoint (pair A L t) = pair A L t
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  obtain ⟨hx,ex⟩ := hh x
  obtain ⟨hy,ey⟩ := hh y
  rw [ContinuousLinearMap.adjoint_inner_left,pair,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left,← ex,← ey]
  exact (hs ⟨_,hx⟩ ⟨_,hy⟩).symm

theorem hermitian_eventually (ht : Represents θ K T p)
    (hs : ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (T t)) (i : ℕ) :
    hermitian (p i) = p i := by
  have he : Remainder K (T - star T) := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [hs] with t hh
    rw [Pi.sub_apply,Pi.star_apply,show star (T t) = T t from hh,sub_self,norm_zero,zero_mul]
  exact hermitian_eq (congrFun ((ht.star.perturb he).unique ht) i)

theorem sandwich {G C : Family (Operators F)} (hG : IsSelfAdjoint G)
    (hC : ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (C t)) (K : ℕ) :
    let N := correction K G
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint ((N*C*N) t) := by
  intro N
  filter_upwards [hC] with t ht
  have hn : star (N t) = N t := congrFun (show star N = N from selfAdjoint hG K) t
  rw [IsSelfAdjoint,Pi.mul_apply,Pi.mul_apply,star_mul,star_mul,hn,show star (C t) = C t from ht,
    mul_assoc]

theorem Chart.real (M : Chart P S p q)
    (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (P t)) (i : ℕ) :
    hermitian (compress (order d) M.g M.c i) = compress (order d) M.g M.c i :=
  hermitian_eventually (compress_rep M.gram M.energy)
    (sandwich (gram_self M.A) (M.graph.self hp) (order d)) i

theorem agree_hermitian {x : Space d} {a b : Modes Unit (Space d) (lattice d)}
    (h : AgreeAt () () x a b) : AgreeAt () () x (hermitian a) (hermitian b) := by
  unfold AgreeAt at *
  filter_upwards [h] with y hy
  funext k
  simp only [hermitian,Pi.smul_apply,Pi.add_apply,Toroidal.adj,hy]

end BerryTabor.Polar
