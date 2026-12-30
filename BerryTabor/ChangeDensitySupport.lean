module

public import BerryTabor.ChangeDensityWindow

@[expose] public section


/-! # Exact support and diagonal trace of the angular change -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac)
variable {d : ℕ} {q p : E d × E d → E d} {t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (c : Fiber.Chart (averageAngle G.S))
    {W : Set (Variables d)} {b : Variables d → ℂ}

def pushed (b : Variables d → ℂ) : Actions d → ℂ :=
  c.pull (rotate (b ∘ index (project q p t a)))

theorem pushed_support (hb : tsupport b ⊆ inputSet G c ∩ W)
    (x : E d × E d) (hx : x ∉ outputSet G c W) :
    pushed G c b (diagPoint x) = 0 := by
  let y := project q p t a
  by_contra hn
  have hh : diagPoint x ∈ c.D := by
    by_contra hh
    apply hn
    rw [pushed,Fiber.Chart.pull,indicator_of_notMem hh]
  let r := c.e.symm (diagPoint x)
  let w := (r.2,x.2)
  have he : r = marker w := Prod.ext (c.first hh) rfl
  have hu : b (diagIndex y w) ≠ 0 := by
    have hz : rotate (b ∘ index y) r ≠ 0 := by
      intro hz
      apply hn
      change c.pull (rotate (b ∘ index y)) (diagPoint x) = 0
      rw [Fiber.Chart.pull,indicator_of_mem hh,show c.e.symm (diagPoint x) = r from rfl,
        hz,smul_zero]
    rw [he] at hz
    exact hz
  have hp := hb (subset_closure (show diagIndex y w ∈ Function.support b from hu))
  have hg : usable G c (firstMixed y (diagIndex y w)) := hp.1.2
  rw [first_diag] at hg
  have hv : c.e r = diagPoint x := c.e.right_inv (c.target hh)
  rw [he,c.eqn,Fiber.total,angle_first hg.2.1] at hv
  have hw : (G.z w).1 = x.1 := congrArg Prod.snd hv
  have hj : (G.z w).2 = w.2 :=
    (congrArg Prod.snd hg.2.1.1.2.2.1 : (project q p t (G.z w)).2 = _)
  have hz : G.z w = x := Prod.ext hw hj
  have hf : project q p t x = w := by rw [← hz]; exact hg.2.1.1.2.2.1
  apply hx
  unfold outputSet
  simp only [mem_ofPred_eq,hf]
  exact ⟨hg,hz,hp.2⟩

theorem pushed_diag (b : Variables d → ℂ)
    {x : E d × E d} (hx : x ∈ outputSet G c W) :
    pushed G c b (diagPoint x) =
      |(jac q p t x).det| • b (diagIndex (project q p t a) (project q p t x)) := by
  let w := project q p t x
  have hg : usable G c w := hx.1
  have hz : G.z w = x := hx.2.1
  have hu : c.e (marker w) = diagPoint x := by
    rw [c.eqn,Fiber.total,angle_first hg.2.1,hz]
    rfl
  have hh := hg.1
  have hd : diagPoint x ∈ c.D := by
    rw [← hu]
    obtain ⟨v,hv,he⟩ := hh
    rwa [← he,c.e.right_inv (c.target hv)]
  have he := c.e.left_inv (c.subset_source hh)
  rw [hu] at he
  have hD := hg.2.2.1
  rw [hz] at hD
  rw [pushed,Fiber.Chart.pull,indicator_of_mem hd,he,hD]
  rfl

theorem pushed_angle (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b)
    (hi : tsupport b ⊆ inputSet G c ∩ W) (hg : ContDiff ℝ ∞ G.S) :
    ContDiff ℝ ∞ (pushed G c b) ∧ HasCompactSupport (pushed G c b) ∧
    ∀ h I J, pairedIntegral G.S (b ∘ index (project q p t a)) h I J =
      angularIntegral (pushed G c b) h I J := by
  let y := project q p t a
  have ha := hb.comp (index_smooth y)
  have hc := index_compact y hb'
  have hu : tsupport (rotate (b ∘ index y)) ⊆ c.domain :=
    index_support y hb' (fun _ hx => (hi hx).1.1)
  have hr : ContDiff ℝ ∞ (rotate (b ∘ index y)) := ha.comp (by fun_prop)
  refine ⟨c.smooth_pull (compact_rotate hc) hu hr,c.compact_pull (compact_rotate hc) hu,?_⟩
  intro h I J
  simp only [pairedIntegral,action_difference hg h]
  exact c.change hu (h,I,J) (fun θ => Bilinear.oscillation h ⟪θ,J-I⟫)

end BerryTabor.Canonical.Transport
