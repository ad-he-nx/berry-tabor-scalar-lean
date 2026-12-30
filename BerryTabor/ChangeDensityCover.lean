module

public import BerryTabor.ChangeDensityModes

@[expose] public section


/-!
# Finite synthesis of mixed integrals over a compact source support

The allowed local representations may have unrelated configuration
charts and shear parameters. The only covering hypothesis asks for one
available representation at each point of the prescribed support.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary Toroidal IntegralActions
open Rare.Box (Label)
open scoped FourierTransform ContDiff
variable {d n : ℕ}

theorem mixed_synthesis {g : E d × E d → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {S : Set (Overlap d)} (hs : ∀ x ∈ tsupport g, ∃ U ∈ S, U.a = x) :
    ∃ (n : ℕ) (f : Fin n → Term d),
      (∀ i, (f i).U ∈ S ∧ HasCompactSupport (f i).A) ∧
      (∀ x, (result f).b (diagPoint x) = g x) ∧
      ∀ h : ℝ, 0 < h → ∀ I J, (∑ i, (f i).U.contribution (f i).A h I J) =
        (result f).evaluate h I J := by
  classical
  choose U hU hcenter using fun x : tsupport g => hs x x.property
  choose V hV χ hχ hk hi he hT using fun x => (U x).realize_principal
  let O (x : E d × E d) := if hx : x ∈ tsupport g then V ⟨x,hx⟩ else univ
  have ho (x) (hx : x ∈ tsupport g) (_ : True) : O x ∈ 𝓝 x := by
    have hu := hV ⟨x,hx⟩
    rw [hcenter] at hu
    rw [show O x = V ⟨x,hx⟩ from dite_eq_left hx]
    exact hu
  obtain ⟨k,y,b,c,hy,hb,_,_,_,hn,hsplit⟩ :=
    LocalCut.split (R := fun _ => True) hg hc isClosed_univ ho
  have hc0 : c = 0 := by
    funext x
    exact image_eq_zero_of_notMem_tsupport (fun hx => hn x hx trivial)
  rw [hc0,zero_add] at hsplit
  let pt (i : Fin k) : tsupport g := ⟨y i,(hy i).1⟩
  have hsub (i : Fin k) : tsupport (b i) ⊆ V (pt i) := by
    have hv : O (y i) = V (pt i) := dite_eq_left (hy i).1
    rw [← hv]
    exact (hb i).2.2.trans inter_subset_left
  choose f hf _ hfc ht _ using fun i => hT (pt i) (b i) (hb i).1 (hsub i)
  refine ⟨k,f,fun i => ⟨by rw [hf]; exact hU _,hfc i⟩,fun x => ?_,fun h hp I J => ?_⟩
  · have hh := congrFun hsplit x
    rw [Finset.sum_apply] at hh
    change (∑ i, (f i).result.b (diagPoint x)) = _
    exact (Finset.sum_congr rfl fun i _ => ht i x).trans hh.symm
  simp_rw [Term.eval _ h hp]
  exact (AngularOutput.combine_eval (fun i => (f i).result) h I J).symm

theorem mixed_modes {g : E d × E d → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {S : Set (Overlap d)} (hs : ∀ x ∈ tsupport g, ∃ U ∈ S, U.a = x) :
    ∃ (n : ℕ) (f : Fin n → Term d),
      (∀ i, (f i).U ∈ S ∧ HasCompactSupport (f i).A) ∧
      (∀ x w, (result f).coefficients 0 () x (integerAction d w) =
        𝓕 (fun y => g (y,x)) (integerAction d w)) ∧
      (∀ k, RapidModes ((result f).coefficients k) ∧
        RapidModes.Uniform ((result f).coefficients k)) ∧
      ∀ k : ℕ, ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
        ∀ θ : Offset d, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z w : Label d,
          ‖(∑ i, (f i).U.contribution (f i).A h
              (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z)) -
            Polar.complexEntry k θ (result f).coefficients h z w‖ ≤ B w * h^k := by
  obtain ⟨k,f,hf,ht,he⟩ := mixed_synthesis hg hc hs
  refine ⟨k,f,hf,(result f).leading_of_trace ht,
    fun j => ⟨(result f).rapid j,(result f).uniform j⟩,fun j => ?_⟩
  obtain ⟨B,hB,hb,herr⟩ := (result f).summable_error j
  refine ⟨B,hB,hb,fun θ h hp hl z w => ?_⟩
  rw [he h hp]
  exact herr θ h hp hl z w

end BerryTabor.Canonical.Transport
