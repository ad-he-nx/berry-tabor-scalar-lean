module

public import BerryTabor.RephaseReturn
public import BerryTabor.ChangeDensityAngular
public import BerryTabor.CanonicalColumns

@[expose] public section


/-! # Location of a packet in the new mixed coordinate -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {φ : Point d → ℝ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d}

/-- The variables h, x, z, J in the coordinates of the receiving patch. -/
def sourcePoint (q Q P : E d × E d → E d) (s : ℝ) (a : E d × E d) : Input d :=
  (0,q a,project Q P s a)

theorem site_pairing (hφ : ContDiff ℝ ∞ φ) (ht : t ≠ 0) (x : E d)
    (y : E d × E d) (v : E d) :
    ⟪site φ t (0,x,y),v⟫ = ⟪x,v⟫ + t * fderiv ℝ φ (x,y) (v,0) := by
  have ha := ((hφ.differentiable (by simp)) (x,y)).hasFDerivAt
  have hb := hasFDerivAt_fst (𝕜 := ℝ) (p := (x,y))
  have hc := ha.add ((hb.inner ℝ hb).const_mul ((2*t)⁻¹))
  rw [site,real_inner_smul_left,Left.momentum (tilted_smooth hφ t),
      show fderiv ℝ (tilted φ t) (x,y) = _ from hc.fderiv]
  change t * (fderiv ℝ φ (x,y) (v,0) + _ * (⟪x,v⟫ + ⟪v,x⟫)) = _
  rw [real_inner_comm v x]
  field_simp
  ring

theorem site_graph (G : Generator q p a t) (H : Generator Q P a s)
    (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) :
    site (moved F H.S s) t (sourcePoint q Q P s a) = (project q p t a).1 := by
  have hp := H.target.self_of_nhds
  have he := hf.lifted.self_of_nhds
  have hq : F (q a) = Q (H.z (project Q P s a)) := by rw [H.source.self_of_nhds,he.1]
  apply ext_inner_right ℝ
  intro v
  rw [sourcePoint,site_pairing (moved_smooth hf.smooth hs s) G.pos.ne',
    moved_differential hf.smooth hp, hq,hp.graph H.pos.ne', H.source.self_of_nhds]
  change _ + t * (⟪P a,fderiv ℝ F (q a) v⟫ + ⟪a.1,(0:E d)⟫) = ⟪q a + t • p a,v⟫
  rw [inner_zero_right,add_zero,he.2,inner_add_left,real_inner_smul_left]

theorem sourcePoint_continuous (G : Generator q p a t) (H : Generator Q P a s) :
    ContinuousAt (sourcePoint q Q P s) a := by
  have hq := G.target.self_of_nhds.1.2.1
  have hQ := H.target.self_of_nhds.1.2.1
  rw [G.source.self_of_nhds] at hq
  rw [H.source.self_of_nhds] at hQ
  exact continuousAt_const.prodMk
    (hq.1.continuousAt.prodMk (hQ.derivative s).continuousAt)

theorem focus_continuous (G : Generator q p a t) : ContinuousAt (focus q p t) a :=
  sourcePoint_continuous G G

end BerryTabor.Canonical.Transport.Rephase
