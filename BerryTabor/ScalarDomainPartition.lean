module

public import BerryTabor.ScalarTestDomain

@[expose] public section


/-! # The cut local equation puts every smooth half-density in the domain -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)

namespace FixedRule
variable {R : FixedRule P k} {h : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

theorem Realizes.local_domain (hr : R.Realizes h q) (i : I) (K : Set M)
    (hK : IsCompact K) (hi : K ⊆ (P.chart i).e.source) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ u : M → ℂ, ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ u →
      tsupport u ⊆ K → ∃ z : (q a).domain, ⇑(z : Lp ℂ 2 m) =ᵐ[m] u := by
  let A := P.chart i
  obtain ⟨ρ,hρ,hone⟩ := Plane.cut_exists
    (hK.image_of_continuousOn (A.e.continuousOn.mono hi)) A.e.open_target
    (image_subset_iff.mpr (hi.trans A.e.mapsTo))
  let W : ChartWindow P := ⟨i,ρ,A.e.target,A.e.open_target,hρ,Subset.rfl⟩
  obtain ⟨σ,_,hs,_⟩ := hr W
  obtain ⟨_,_,_,ha⟩ := hs.equation
  filter_upwards [ha] with a he
  intro u hu ht
  obtain ⟨v,hv,hv'⟩ := A.push_amp K hK hi ht hu
  obtain ⟨r,_,hh⟩ := he
  have hc : tsupport (v : E d → ℂ) ⊆ tsupport ρ.val :=
    hv'.trans fun x hx => subset_tsupport _ ((hone x hx).self_of_nhds.trans_ne one_ne_zero)
  obtain ⟨_,hg⟩ := (hh v hc).2
  exact ⟨⟨_,LinearPMap.mem_domain_of_mem_graph hg⟩,P.insert_push i (ht.trans hi) hv⟩

theorem Realizes.smooth_domain [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E d) ∞ M]
    (hr : R.Realizes h q) : SmoothDomain m d q := by
  obtain ⟨N,⟨B⟩⟩ := P.finite_rack
  let f (i : Fin N) := (B.pair.test i).val
  have ht (i : Fin N) := hr.local_domain (B.cover.label i) (tsupport (f i))
    (isClosed_tsupport _).isCompact (fun _ hx => B.member (B.pair.supported i hx))
  filter_upwards [eventually_all.mpr ht] with a ha
  intro u hu hmem
  let v (i : Fin N) (x : M) := ((f i x ^ 2 : ℝ) : ℂ) * u x
  have hs (i : Fin N) : ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ (v i) := by
    have hc : ContDiff ℝ ∞ (fun z : ℝ × ℂ => ((z.1^2:ℝ):ℂ) * z.2) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow 2)).mul contDiff_snd
    exact hc.contMDiff.comp ((B.pair.smooth i).prodMk_space hu)
  have hc (i : Fin N) : tsupport (v i) ⊆ tsupport (f i) := by
    apply closure_mono
    intro x hx hh
    exact hx (by simp [v,show f i x = 0 from hh])
  choose z hz using fun i => ha i (v i) (hs i) (hc i)
  have he : hmem.toLp u = ∑ i, (z i : Lp ℂ 2 m) := by
    apply Lp.ext
    filter_upwards [hmem.coeFn_toLp,Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => (z i : Lp ℂ 2 m)),ae_all_iff.mpr hz] with x hx hy hh
    rw [hx,hy]
    simp only [hh,v,← Finset.sum_mul,← Complex.ofReal_sum,f,B.pair.sum,
      Complex.ofReal_one,one_mul]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => (z i).property)

end FixedRule
end BerryTabor.Canonical.Unity
