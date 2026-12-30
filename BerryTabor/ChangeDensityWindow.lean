module

public import BerryTabor.ChangeDensityAngle
public import BerryTabor.TransverseAngular

@[expose] public section


/-!
# Localizing the two action variables on the angular diagonal

The angular output vanishes off the image of the relevant mixed patch.
This keeps different inverse branches from being counted twice.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac)
variable {d : ℕ}

def diagPoint (x : E d × E d) : Actions d := ((0,x.2,x.2),x.1)
def diagIndex (y w : E d × E d) := index y (0,w.1,w.2,w.2)
def firstMixed (y : E d × E d) (v : Variables d) := y + v.1

theorem restore_diag (y w : E d × E d) :
    restoreAction y (diagIndex y w) = marker w := by
  simp [restoreAction,diagIndex,index,marker,add_sub_cancel]

theorem first_diag (y w : E d × E d) :
    firstMixed y (diagIndex y w) = w := by
  exact add_sub_cancel _ _

variable {q p : E d × E d → E d} {t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (c : Fiber.Chart (averageAngle G.S))

def usable (w : E d × E d) : Prop :=
  marker w ∈ c.domain ∧ GeneratedAt q p t G.z G.S w ∧
  c.density (diagPoint (G.z w)) = |(jac q p t (G.z w)).det| ∧
  0 < |(jac q p t (G.z w)).det|

theorem usable_near (hc : marker (project q p t a) ∈ c.domain) :
    ∀ᶠ w in 𝓝 (project q p t a), usable G c w := by
  have hm : Continuous (marker (m := d)) := by unfold marker; fun_prop
  have hz := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hz
  filter_upwards [hm.continuousAt.eventually (c.domain_open.eventually_mem hc),
    eventually_eventually_nhds.mpr G.target,
    hz.eventually (eventually_eventually_nhds.mpr G.source)] with w hw hg hs
  have he := hg.self_of_nhds.1.2.2.1
  let L : Generator q p (G.z w) t := ⟨G.pos,G.z,G.S,hs,by rw [he]; exact hg⟩
  have hD : c.density (diagPoint (G.z w)) = |(jac q p t (G.z w)).det| :=
    angle_density L c (by rw [he]; exact hw)
  refine ⟨hw,hg.self_of_nhds,hD,?_⟩
  rw [← hD]
  have hu : c.e (marker w) = diagPoint (G.z w) := by
    have hj : (G.z w).2 = w.2 := (congrArg Prod.snd he : (project q p t (G.z w)).2 = _)
    rw [c.eqn,Fiber.total,angle_first hg.self_of_nhds,diagPoint,hj]
    rfl
  have hh : diagPoint (G.z w) ∈ c.D := by
    rw [← hu]
    obtain ⟨v,hv,he'⟩ := hw
    rwa [← he',c.e.right_inv (c.target hv)]
  unfold diagPoint at hh ⊢
  rw [Fiber.Chart.density,c.transverse_eq hh]
  exact abs_pos.mpr (c.det_ne_zero hh)

def inputSet : Set (Variables d) :=
  restoreAction (project q p t a) ⁻¹' c.domain ∩
    {v | usable G c (firstMixed (project q p t a) v)}

theorem inputSet_near (hc : marker (project q p t a) ∈ c.domain) :
    inputSet G c ∈ 𝓝 0 := by
  let y := project q p t a
  have hm : restoreAction y 0 = marker y := by simp [restoreAction,marker]
  have hv : restoreAction y ⁻¹' c.domain ∈ 𝓝 (0 : Variables d) :=
    (show Continuous (restoreAction y) by unfold restoreAction; fun_prop).continuousAt.preimage_mem_nhds
      (c.domain_open.mem_nhds (hm.symm ▸ hc))
  have hi : Tendsto (firstMixed y) (𝓝 0) (𝓝 y) := by
    have ht := (show Continuous (firstMixed y) by unfold firstMixed; fun_prop).tendsto 0
    rw [show firstMixed y 0 = y by simp [firstMixed]] at ht
    exact ht
  exact inter_mem hv (hi.eventually (usable_near G c hc))

def outputSet (W : Set (Variables d)) : Set (E d × E d) :=
  {x | usable G c (project q p t x) ∧ G.z (project q p t x) = x ∧
    diagIndex (project q p t a) (project q p t x) ∈ W}

theorem outputSet_near (hc : marker (project q p t a) ∈ c.domain)
    {W : Set (Variables d)} (hW : W ∈ 𝓝 0) :
    outputSet G c W ∈ 𝓝 a := by
  let y := project q p t a
  have h := G.target.self_of_nhds.1.2.1
  rw [G.source.self_of_nhds] at h
  have ht := (h.derivative t).continuousAt.tendsto
  have hi := (show Continuous (diagIndex y) by unfold diagIndex index; fun_prop).tendsto y
  rw [show diagIndex y y = 0 by simp [diagIndex,index]] at hi
  filter_upwards [ht.eventually (usable_near G c hc),G.source,(hi.comp ht).eventually hW]
    with x h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end BerryTabor.Canonical.Transport
