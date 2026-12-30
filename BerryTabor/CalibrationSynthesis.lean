module

public import BerryTabor.CalibrationRealize
public import BerryTabor.ChangeDensityModes

@[expose] public section


/-!
# Finite synthesis on intersections of calibrated charts

Two fixed chart pieces can be used on their entire intersection after
any prescribed deck shift. The cutoff and amplitude split is finite and
independent of both actions and h.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary Maslov Maslov.Geometry Transport Transport.Inertia
open Rare.Box (Label)
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} {C : Configurations D J}
    {c : C.Choice} {S : C.Primitive} {i j : J} {a b : Cover D} {t s : ℝ}
    (L : Piece c S i a t) (R : Piece c S j b s)

def intersection (k : Label d) : Set (E d × E d) :=
  L.source ∩ {y | y + (latticeMap d k,0) ∈ R.source}

structure LocalTerm (k : Label d) where
  T : Pair L R
  shift_eq : T.k = k
  χ : Data d → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ T.admissible
  one : χ =ᶠ[𝓝 T.overlap.base] 1
  g : E d × E d → ℂ
  regular : ContDiff ℝ ∞ g
  small : HasCompactSupport g

def LocalTerm.eval {L : Piece c S i a t} {R : Piece c S j b s} {k : Label d} (P : LocalTerm L R k) (h : ℝ) (I J : E d) :=
  P.T.weighted (P.T.packet P.χ P.g) h I J / (h:ℂ)^d

theorem synthesis (k : Label d) {g : E d × E d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ intersection L R k) :
    ∃ (n : ℕ) (f : Fin n → LocalTerm L R k) (B : AngularOutput d),
      g = ∑ i, (f i).g ∧ (∀ x, B.b (diagPoint x) = g x) ∧
      ∀ h : ℝ, 0 < h → ∀ I J, c.sampled J h →
        (∑ i, (f i).eval h I J) = B.evaluate h I J := by
  classical
  have hh (x : tsupport g) : ∃ T : Pair L R, T.x.val = x.val ∧ T.k = k := by
    obtain ⟨hl,hr⟩ := hs x.property
    obtain ⟨u,hu,hu'⟩ := hl
    obtain ⟨y,hy,_⟩ := L.inside u hu
    have he : x.val = y.val := hu'.symm.trans hy
    rw [he] at hr
    obtain ⟨T,ht,hk⟩ := pair_at L R (x := y) (k := k) ⟨u,hu,hy⟩ hr
    exact ⟨T,by rw [ht,he],hk⟩
  choose T hcenter hk using hh
  choose V hV χ hχ hcomp hi he hT using fun x => (T x).realizes
  let O (x : E d × E d) := if hx : x ∈ tsupport g then V ⟨x,hx⟩ else univ
  have ho (x) (hx : x ∈ tsupport g) (_ : True) : O x ∈ 𝓝 x := by
    have hu := hV ⟨x,hx⟩
    rw [hcenter] at hu
    rw [show O x = V ⟨x,hx⟩ from dite_eq_left hx]
    exact hu
  obtain ⟨n,y,b,c',hy,hb,_,_,_,hn,hsplit⟩ :=
    LocalCut.split (R := fun _ => True) hg hc isClosed_univ ho
  have hc0 : c' = 0 := by
    funext x
    exact image_eq_zero_of_notMem_tsupport (fun hx => hn x hx trivial)
  rw [hc0,zero_add] at hsplit
  let pt (i : Fin n) : tsupport g := ⟨y i,(hy i).1⟩
  have hsub (i : Fin n) : tsupport (b i) ⊆ V (pt i) := by
    have hv : O (y i) = V (pt i) := dite_eq_left (hy i).1
    rw [← hv]
    exact (hb i).2.2.trans inter_subset_left
  choose F ht hf using fun i => hT (pt i) (b i) (hb i).1 (hsub i)
  let f (i : Fin n) : LocalTerm L R k := ⟨T (pt i),hk _,χ (pt i),hχ _,hcomp _,hi _,he _,
    b i,(hb i).1,(hb i).2.1⟩
  refine ⟨n,f,AngularOutput.combine F,hsplit,fun x => ?_,fun h hp I J hj => ?_⟩
  · have hh' := congrFun hsplit x
    rw [Finset.sum_apply] at hh'
    change (∑ i, (F i).b (diagPoint x)) = _
    exact (Finset.sum_congr rfl fun i _ => ht i x).trans hh'.symm
  rw [AngularOutput.combine_eval]
  exact Finset.sum_congr rfl fun i _ => hf i h hp I J hj

end BerryTabor.Canonical.Calibration.Configurations
