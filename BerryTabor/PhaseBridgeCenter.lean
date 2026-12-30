module

public import BerryTabor.PhaseBridgeHessian
public import BerryTabor.CanonicalGenerator

@[expose] public section


/-!
# Moving critical section and critical value

The first projection is taken at the *right* action in the critical
section.  The left action remains free.  This distinction gives the
off-diagonal phase difference needed for the angular transform.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def center (q p : V × V → V) (s : ℝ) (a : V × V) :=
  (q a, q a + s • p a)

variable {q p : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator q p a s)

theorem section_data :
    ∀ᶠ u in 𝓝 (project q p t a),
      GeneratedAt q p t G.z G.S u ∧
      (∀ᶠ w in 𝓝 ((center q p s (G.z u)).2,u.2), GeneratedAt q p s H.z H.S w) ∧
      H.z ((center q p s (G.z u)).2,u.2) = G.z u := by
  have hc := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hc
  have hp := H.target.self_of_nhds.1.2.1
  rw [H.source.self_of_nhds] at hp
  have he := ((hp.derivative s).continuousAt.tendsto.comp hc).eventually
    (eventually_eventually_nhds.mpr H.target)
  filter_upwards [G.target,hc.eventually H.source,he] with u hu hz hw
  have hj : (G.z u).2 = u.2 := (congrArg Prod.snd hu.1.2.2.1 :
    (project q p t (G.z u)).2 = _)
  have heq : ((center q p s (G.z u)).2,u.2) = project q p s (G.z u) := Prod.ext rfl hj.symm
  rw [heq]
  exact ⟨hu,hw,hz⟩

theorem center_smooth (s : ℝ) :
    ∀ᶠ u in 𝓝 (project q p t a), ContDiffAt ℝ ∞ (center q p s ∘ G.z) u := by
  filter_upwards [G.target] with u hu
  have hx := hu.1.2.1.1.comp u hu.1.1
  have hp := hu.1.2.1.2.1.comp u hu.1.1
  exact hx.prodMk (hx.add (hp.const_smul s))

theorem center_critical :
    ∀ᶠ u in 𝓝 (project q p t a),
      fderiv ℝ (transverse H.S s t u) (center q p s (G.z u)) = 0 := by
  filter_upwards [section_data G H] with u hu
  rw [critical_iff H.pos.ne' G.pos.ne' hu.2.1.self_of_nhds, hu.2.2]
  exact ⟨rfl,hu.1.1.2.2.1⟩

/-- The nondegenerate section persists for every nearby right action
and every nearby first mixed position. -/
theorem center_hess [FiniteDimensional ℝ V] :
    ∀ᶠ u in 𝓝 (project q p t a),
      ∃ D : (V × V) ≃L[ℝ] ((V × V) →L[ℝ] ℝ),
        D.toContinuousLinearMap = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ
          (transverse H.S s t u)) (center q p s (G.z u)) := by
  filter_upwards [section_data G H] with u hu
  exact transverse_nonzero H.pos.ne' G.pos.ne' hu.2.1 hu.1.1 hu.2.2

/-- Off the diagonal the value after the transverse stationary phase
is exactly the difference of the *same* generating function evaluated
at two actions, when both branches use the same primitive. -/
theorem center_value (F : V × V → ℝ)
    (hg : ∀ᶠ r in 𝓝 a, G.S (project q p t r) =
      F r + ⟪r.1,r.2⟫ + t/2 * ⟪p r,p r⟫)
    (hh : ∀ᶠ r in 𝓝 a, H.S (project q p s r) =
      F r + ⟪r.1,r.2⟫ + s/2 * ⟪p r,p r⟫) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ I : V,
      transverse H.S s t u (center q p s (G.z u)) - G.S (u.1,I) =
        G.S u - G.S (u.1,I) := by
  have hc := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hc
  filter_upwards [G.target,hc.eventually hg,hc.eventually hh] with u hu ht hs I
  apply congrArg (· - G.S (u.1,I))
  have he := hu.1.2.2.1
  rw [he] at ht
  have hy : u.1 = q (G.z u) + t • p (G.z u) := (congrArg Prod.fst he).symm
  have hj : u.2 = (G.z u).2 := (congrArg Prod.snd he : (project q p t (G.z u)).2 = _).symm
  have hz : ((center q p s (G.z u)).2,u.2) = project q p s (G.z u) := Prod.ext rfl hj
  unfold transverse phase
  dsimp only
  rw [hz,hs,ht,hy]
  simp only [center,add_sub_cancel_left,real_inner_smul_left,real_inner_smul_right]
  have h₁ := G.pos.ne'
  have h₂ := H.pos.ne'
  field_simp
  ring

end BerryTabor.Canonical.PhaseBridge
