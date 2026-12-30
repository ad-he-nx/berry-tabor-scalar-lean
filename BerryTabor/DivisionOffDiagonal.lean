module

public import BerryTabor.DivisionWindowOutput

@[expose] public section


/-! # From the ordinary off-diagonal kernel condition to pseudolocality -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure m]
open SmoothRemainder

/-- On separated compact sets the action is integration against a continuous
kernel of size O(h). Its extension off their product is arbitrary. -/
def OffDiagonal (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ K F : Set M, IsCompact K → IsCompact F → Disjoint K F →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ L : C(M × M, ℂ), (∀ x y, ‖L (x,y)‖ ≤ h*E) ∧
        ∀ v : (P h).domain, Supported (v : Lp ℂ 2 m) K →
          ∀ᵐ x ∂m, x ∈ F → P h v x = op m m L (v : Lp ℂ 2 m) x

variable [T2Space M]

def truncate (hg : A.LocalCut g) (L : C(M × M, ℂ)) : C(M × M, ℂ) :=
  ⟨fun z => ((1 - (A.baseCut g).val z.1:ℝ):ℂ) * L z,
    (Complex.continuous_ofReal.comp
      (continuous_const.sub (hg.continuous.comp continuous_fst))).mul L.continuous⟩

theorem truncate_op (hg : A.LocalCut g) (L : C(M × M, ℂ)) (v : Lp ℂ 2 m) :
    ∀ᵐ x ∂m, op m m (truncate hg L) v x =
      ((1 - (A.baseCut g).val x:ℝ):ℂ) * op m m L v x := by
  filter_upwards [formula m m (truncate hg L) v,formula m m L v] with x hx hy
  rw [hx,hy,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp [truncate,mul_assoc]

theorem OffDiagonal.separated (ho : OffDiagonal P) : A.Separated P := by
  intro f g hf hg hn
  obtain ⟨E,hE,he⟩ := ho _ _ hf.compact (isClosed_tsupport _).isCompact (hf.separate hn)
  refine ⟨2 * E,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  obtain ⟨L,hL,hl⟩ := hh
  refine ⟨truncate hg L,?_,?_⟩
  · intro x y
    have hu : ‖1 - (A.baseCut g).val x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one,Real.norm_eq_abs]; linarith [(A.baseCut g).bound x])
    simp only [truncate,ContinuousMap.coe_mk,norm_mul,Complex.norm_real]
    exact (mul_le_mul hu (hL x y) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · rintro v ⟨u,hu⟩
    have hv : Supported (v : Lp ℂ 2 m) (A.baseSupport f) := hu ▸ supported_input hf u
    rw [inserted_pull]
    apply Lp.ext
    filter_upwards [hl v hv,truncate_op hg L v,(A.baseCut g).op_apply (P h v),
      Lp.coeFn_sub (P h v) ((A.baseCut g).op m (P h v))] with x hx ht hg' hs
    rw [ht,hs,Pi.sub_apply,hg',← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub]
    by_cases hz : 1 - (A.baseCut g).val x = 0
    · simp [hz]
    · rw [hx (subset_closure hz)]

end BerryTabor.Toroidal.FourierLocal.Coordinate
