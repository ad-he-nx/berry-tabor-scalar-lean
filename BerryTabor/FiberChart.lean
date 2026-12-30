module

public import BerryTabor.CanonicalInverse
public import BerryTabor.MorsePullback

@[expose] public section


/-! # Smooth changes of integration coordinates with parameters -/
noncomputable section
namespace BerryTabor.Fiber
open Set Filter Topology MeasureTheory Stationary
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × E m → E m}

def total (g : P × E m → E m) (u : P × E m) := (u.1,g u)

structure Chart (g : P × E m → E m) where
  smooth : ContDiff ℝ ∞ g
  e : OpenPartialHomeomorph (P × E m) (P × E m)
  eqn : (e : P × E m → P × E m) = total g
  D : Set (P × E m)
  opened : IsOpen D
  target : D ⊆ e.target
  inverse : ∀ y ∈ D, ContDiffAt ℝ ∞ e.symm y

namespace Chart
variable (c : Chart g)
def domain := c.e.symm '' c.D

theorem domain_open : IsOpen c.domain :=
  c.e.symm.isOpen_image_of_subset_source c.opened c.target

theorem subset_source : c.domain ⊆ c.e.source :=
  image_subset_iff.mpr fun _ hy => c.e.map_target (c.target hy)

theorem first {y} (hy : y ∈ c.D) : (c.e.symm y).1 = y.1 := by
  have he := c.e.right_inv (c.target hy)
  rw [c.eqn] at he
  exact (congrArg Prod.fst he : (total g (c.e.symm y)).1 = y.1)

def back (p : P) (x : E m) := (c.e.symm (p,x)).2

def sectionAt (p : P) := {x | (p,x) ∈ c.D}


theorem open_section (p : P) : IsOpen (c.sectionAt p) :=
  c.opened.preimage (continuous_const.prodMk continuous_id)

theorem back_eq {p : P} {x : E m} (hx : x ∈ c.sectionAt p) :
    c.e.symm (p,x) = (p,c.back p x) := Prod.ext (c.first hx) rfl

theorem right {p : P} {x : E m} (hx : x ∈ c.sectionAt p) :
    g (p,c.back p x) = x := by
  have he := c.e.right_inv (c.target hx)
  rw [c.back_eq hx,c.eqn] at he
  exact congrArg Prod.snd he

theorem back_smooth {p : P} {x : E m} (hx : x ∈ c.sectionAt p) :
    ContDiffAt ℝ ∞ (c.back p) x := by
  have he := c.inverse (p,x) hx
  exact (he.comp x (contDiffAt_const.prodMk contDiffAt_id)).snd

theorem inj (p : P) : InjOn (c.back p) (c.sectionAt p) :=
  fun _ hx _ hy he => (c.right hx).symm.trans ((congrArg (fun y => g (p,y)) he).trans (c.right hy))

end Chart

theorem chart_exists [FiniteDimensional ℝ P] (hs : ContDiff ℝ ∞ g) (a : P × E m)
    (hi : Function.Injective (fderiv ℝ (total g) a)) :
    ∃ c : Chart g, a ∈ c.domain := by
  let L := (fderiv ℝ (total g) a).toLinearMap
  have hb : Function.Bijective L := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let T := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
  have hc : ContDiff ℝ ∞ (total g) := contDiff_fst.prodMk hs
  obtain ⟨e,he,hx,hh⟩ := Canonical.near_equiv (x₀ := a) (T := T)
    (.of_forall fun _ => hc.contDiffAt) ((hc.differentiable (by simp)) a).hasFDerivAt
  obtain ⟨D,hD,ho,hy⟩ := mem_nhds_iff.mp hh
  refine ⟨⟨hs,e,he,D ∩ e.target,ho.inter e.open_target,inter_subset_right,
    fun _ hu => hD hu.1⟩,e a,⟨?_,e.map_source hx⟩,e.left_inv hx⟩
  rwa [he]

end BerryTabor.Fiber

