module

public import BerryTabor.OverlapRead
public import BerryTabor.LocalCut

@[expose] public section


/-! # Finite decomposition into mixed terms and one rapidly small remainder -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open MeasureTheory Set Filter Topology Stationary Toroidal
open Rare.Box (Label)
open scoped ContDiff
variable {d n : ℕ} {a c : Arena d → ℂ} {φ : Arena d → ℝ} {θ : Offset d}

theorem split_value (b : Fin n → Arena d → ℂ)
    (hp : ContDiff ℝ ∞ φ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (ht : ∀ i, HasCompactSupport (b i))
    (he : a = c + ∑ i, b i) (h : ℝ) (I J : E d) :
    value φ a h I J = value φ c h I J + ∑ i, value φ (b i) h I J := by
  let f (u : Arena d → ℂ) (v : Integration d) :=
    slice u (h,I,J) v * Nonstationary.wave (slice φ (h,I,J)) h v
  have hf : f a = fun v => f c v + ∑ i, f (b i) v := by
    funext v
    simp [he,f,slice,Finset.sum_apply,add_mul,Finset.sum_mul]
  change (∫ v, f a v) / (h:ℂ)^d =
    (∫ v, f c v) / (h:ℂ)^d + ∑ i, (∫ v, f (b i) v) / (h:ℂ)^d
  have hbi (i) : Integrable (f (b i)) := integrable hp (hb i) (ht i) _ _
  rw [hf,integral_add (integrable hp hc hk _ _) (integrable_finsetSum _ (fun i _ => hbi i)),
    integral_finsetSum _ (fun i _ => hbi i),add_div,Finset.sum_div]

def Covered (θ : Offset d) (φ : Arena d → ℝ) (a : Arena d → ℂ) :=
  ∀ x ∈ tsupport a, stationary φ x → Nonempty (Reading θ φ x)

def matrix (θ : Offset d) (φ : Arena d → ℝ) (a : Arena d → ℂ) (h : ℝ) (z w : Label d) :=
  value φ a h (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z)

/-- The same finite list works to every order. In particular a pair
    with no critical point at zero needs no local expansion at all. -/
theorem Covered.split (h : Covered θ φ a) (hp : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ (n : ℕ) (f : Fin n → Term d), ∀ N : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖matrix θ φ a t z w - ∑ i, (f i).U.contribution (f i).A t
        (Polar.actionPoint θ t (z+w)) (Polar.actionPoint θ t z)‖ ≤ C*t^N := by
  classical
  let K := {x | x ∈ tsupport a ∧ stationary φ x}
  let R (x : K) := (h x x.property.1 x.property.2).some
  let V (x : Arena d) := if hx : x ∈ K then (R ⟨x,hx⟩).region else univ
  have hv (x) (hx : x ∈ tsupport a) (hs : stationary φ x) : V x ∈ 𝓝 x := by
    rw [show V x = (R ⟨x,⟨hx,hs⟩⟩).region from dite_eq_left _]
    exact (R ⟨x,⟨hx,hs⟩⟩).near
  obtain ⟨n,y,b,c,hy,hb,hd,hk,_,hn,he⟩ := LocalCut.split ha hc (closed hp) hv
  let Q (i : Fin n) := R ⟨y i,hy i⟩
  have hi (i) : tsupport (b i) ⊆ (Q i).region := by
    have hu : V (y i) = (Q i).region := dite_eq_left (hy i)
    rw [← hu]
    exact (hb i).2.2.trans inter_subset_left
  let f (i : Fin n) := (Q i).term (hb i).1 (hb i).2.1 (hi i)
  refine ⟨n,f,fun N => ?_⟩
  obtain ⟨C,hC,hc'⟩ := away hp hd hk hn N
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',self_mem_nhdsWithin] with t ht (hh : 0 < t) z w
  let I := Polar.actionPoint θ t (z+w)
  let J := Polar.actionPoint θ t z
  have hterm (i : Fin n) : value φ (b i) t I J = (f i).U.contribution (f i).A t I J :=
    (Q i).evaluation hp (hb i).1 (hb i).2.1 (hi i) hh z w
  change ‖value φ a t I J - ∑ i, (f i).U.contribution (f i).A t I J‖ ≤ _
  rw [split_value b hp hd hk (fun i => (hb i).1) (fun i => (hb i).2.1) he,
    Finset.sum_congr rfl (fun i _ => hterm i),add_sub_cancel_right]
  exact ht I J

end BerryTabor.Canonical.Transport.Integral
