module

public import BerryTabor.ChangeSignatureTranslate

@[expose] public section


/-! # A common normalized primitive for different charts and angle lifts -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov Maslov.Geometry
open Rare.Box (Label)
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {a u : E d × E d} {s t : ℝ} {q p Q P Q' P' : E d × E d → E d}
    {S : E d × E d → ℝ} {D : Set (E d)} {x : Cover D} {k : Label d}

def fixed (G : Generator q p a t) (S : E d × E d → ℝ) :=
  ∀ᶠ y in 𝓝 a, G.S (project q p t y) = Deck.lifted S p t y

theorem fixed_at {b : E d × E d} (G : Patch q p b t) (hu : u ∈ G.D)
    (hx : G.z u = a) (hG : Deck.Aligned G S) :
    fixed (PhaseBridge.recenterAt G hu hx) S := by
  let L := PhaseBridge.recenterAt G hu hx
  have hc := ((canonical L).derivative t).continuousAt
  have he : project q p t a = u := by rw [← hx]; exact (G.good _ hu).1.2.2.1
  have hv := G.opened.eventually_mem hu
  rw [← he] at hv
  filter_upwards [L.source,hc.eventually hv] with y hy hz
  change G.S (project q p t y) = _
  change G.z _ = _ at hy
  rw [hG _ hz,hy]

theorem fixed_lift (ho : IsOpen D) (hs : PeriodicPrimitive S D)
    (R : Generator Q' P' (shift k x).val s)
    (m : PhaseBridge.Match Q P Q' P' x.val (latticeMap d k)) (hr : fixed R S) :
    fixed (PhaseBridge.liftGenerator R m 0) S := by
  let δ := latticeMap d k
  have ht : Tendsto (fun y => y + (δ,(0:E d))) (𝓝 x.val) (𝓝 (shift k x).val) :=
    continuousAt_id.add continuousAt_const
  have hu : ∀ᶠ y : E d × E d in 𝓝 x.val, y.2 ∈ D :=
    continuous_snd.continuousAt.eventually (ho.mem_nhds x.property.2)
  filter_upwards [ht.eventually hr,m.near,hu] with y hy hm hD
  have hp : S (y + (δ,0)) = S y := by
    change S ((y.1,y.2)+(δ,0)) = _
    rw [Prod.mk_add_mk,add_zero]
    exact hs k _ _ hD
  have hw : P' (y + (δ,0)) = P y := hm.momentum.eq_of_nhds.symm
  change PhaseBridge.adjusted R.S δ 0 (project Q P s y) = _
  change R.S (project Q' P' s (y+(δ,0))) = _ at hy
  have hu' : project Q P s y = project Q' P' s (y+(δ,0)) := hm.projects s
  rw [PhaseBridge.adjusted,hu',hy,Deck.lifted,Deck.lifted,hp,hw]
  simp only [project,Prod.snd_add,Prod.fst_add,add_zero,inner_add_left,real_inner_comm δ y.2]
  ring

theorem align (ho : IsOpen D) (hs : PeriodicPrimitive S D)
    (G : Generator q p x.val t) (R : Generator Q' P' (shift k x).val s)
    (m : PhaseBridge.Match Q P Q' P' x.val (latticeMap d k))
    (hg : fixed G S) (hr : fixed R S) :
    SamePrimitive G (PhaseBridge.liftGenerator R m 0) :=
  ⟨S,hg,fixed_lift ho hs R m hr⟩

end BerryTabor.Canonical.Transport.Inertia
