module

public import BerryTabor.MatchingPatchMaps
public import BerryTabor.RareGraphBasis

@[expose] public section


/-!
# Compact graph and semiboundedness of the physical operator
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open IntegralActions (lattice coord Space)
open Rare.Box (Point)
open scoped ContDiff

variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {P : F →ₗ.[ℂ] F} {c : ℝ} {K : F →L[ℂ] F}

theorem DiscreteBasis.semibounded (D : DiscreteBasis P) (hs : IsSelfAdjoint P) :
    ∃ m : ℝ, Semibounded P m := by
  obtain ⟨m,hm⟩ := lower_bound D.finite
  refine ⟨m,fun x => ?_⟩
  refine hasSum_le ?_ ((Matching.parseval D.basis (x:F)).mul_left m)
    (Complex.hasSum_re (D.basis.hasSum_inner_mul_inner (x:F) (P x)))
  intro i
  rw [D.coeff hs,mul_left_comm,Complex.re_ofReal_mul,
    ← inner_conj_symm (x:F) (D.basis i),Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

omit [CompleteSpace F] in
theorem Inverts.graph (hr : Inverts P c K) : IsCompactOperator (graphProjection P) := by
  have he : graphProjection P = K.comp (shifted P c) := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,hx⟩ := P.mem_graph_iff'.mp y.property
    change y.val.1 = K (y.val.2 + (c:ℂ) • y.val.1)
    rw [← hx]
    exact (hr.left x).symm
  rw [he]
  exact hr.compact.comp_clm _

theorem concrete_graph (hs : IsSelfAdjoint P) (hr : Inverts P c K) (D : DiscreteBasis P) :
    CompactGraph P :=
  ⟨hs,D.semibounded hs,hr.graph⟩

namespace RapidModes.GrowingLower

variable {d : ℕ} {f : Point d → ℝ} (A : GrowingLower f) (θ : Offset d)

theorem general_graph (U : ℝ → G ≃ₗᵢ[ℂ] State d) {R : ℝ → Operator d}
    (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (R h))
    (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (transport (U h) (A.general θ R h)) := by
  filter_upwards [A.spectral θ hf hs hn,A.relative_small θ hn,hs,self_mem_nhdsWithin]
    with h he hu hb (hp : 0 < h)
  obtain ⟨_,K,hK⟩ := hb.compact (finite_location θ hf hp.ne') (fun _ => A.pos _)
    (hu.trans_lt (by norm_num))
  exact concrete_graph (transport_sa _ he.1) (hK.transport (U h)) (he.2.some.transport (U h))

theorem physical_graph (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (A.physical θ h) := by
  apply A.general_graph θ (fun _ => torusUnitary d) hf
    (small.mono fun _ hh => A.balanced θ hh)
  simp only [sub_self,norm_zero,zero_div]
  exact tendsto_const_nhds

end RapidModes.GrowingLower
end BerryTabor.Toroidal
