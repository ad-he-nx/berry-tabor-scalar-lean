module

public import BerryTabor.RarePrincipalFull

@[expose] public section


/-!
# Redrawing one dyadic block of the compact probe

Any continuous observable on the compact draw space and the unit cube is
uniformly insensitive to changing a sufficiently late block. A finite
subcover selects the finitely many relevant coordinates for each tolerance.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Cube
open Rare.Box Probe

variable {d : ℕ}

abbrev Choices (d : ℕ) (h : ℝ) :=
  ↥(selected d {0} (dyadicScale h)) → CoeffVector d

def redraw (h : ℝ) (ξ : Draw d) (v : Choices d h) : Draw d := by
  classical
  exact fun i => if hi : i ∈ selected d {0} (dyadicScale h) then v ⟨i,hi⟩ else ξ i

theorem redraw_apply (h : ℝ) (ξ : Draw d) (v : Choices d h)
    (q : ↥(selected d {0} (dyadicScale h))) : redraw h ξ v q.val = v q := by
  simp [redraw,q.property]

theorem redraw_outside (h : ℝ) (ξ : Draw d) (v : Choices d h) {i : Index d}
    (hi : i ∉ selected d {0} (dyadicScale h)) : redraw h ξ v i = ξ i := by
  simp [redraw,hi]

theorem continuous_redraw (h : ℝ) (ξ : Draw d) : Continuous (redraw h ξ) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ selected d {0} (dyadicScale h)
  · simp only [redraw, dite_eq_left hi]
    exact continuous_apply _
  · simp only [redraw, dite_eq_right hi]
    exact continuous_const

theorem rest_redraw (h : ℝ) (ξ : Draw d) (v : Choices d h) :
    rest (selected d {0} (dyadicScale h)) (redraw h ξ v) =
      rest (selected d {0} (dyadicScale h)) ξ := by
  funext i
  exact redraw_outside h ξ v i.property

theorem redraw_escape (i : Index d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, i ∉ selected d {0} (dyadicScale h) := by
  filter_upwards [dyadicScale_tendsto.eventually (eventually_gt_atTop i.2.1)] with h hh
  exact fun hi => hh.ne (mem_selected.mp hi).2

def values (f : Draw d → Point d → ℝ) (h : ℝ) : Set ℝ :=
  {u | ∃ (ξ : Draw d) (v : Choices d h) (x : Point d),
    x ∈ core 0 1 ∧ u = |f (redraw h ξ v) x - f ξ x|}

def error (f : Draw d → Point d → ℝ) (h : ℝ) : ℝ := sSup (values f h)

lemma values_nonempty (f : Draw d → Point d → ℝ) (h : ℝ) : (values f h).Nonempty := by
  let ξ : Draw d := fun _ => zeroVector d
  let v : Choices d h := fun _ => zeroVector d
  exact ⟨_,ξ,v,0,⟨le_rfl,fun _ => le_add_of_nonneg_right zero_le_one⟩,rfl⟩

lemma values_bdd {f : Draw d → Point d → ℝ} (hf : Continuous (Function.uncurry f)) (h : ℝ) :
    BddAbove (values f h) := by
  have hc : IsCompact ((univ : Set (Draw d)) ×ˢ core (0 : Point d) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨K+K, ?_⟩
  rintro _ ⟨ξ,v,x,hx,rfl⟩
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (hK (redraw h ξ v,x) ⟨mem_univ _,hx⟩)
    (hK (ξ,x) ⟨mem_univ _,hx⟩))

lemma error_bound {f : Draw d → Point d → ℝ} (hf : Continuous (Function.uncurry f))
    (h : ℝ) (ξ : Draw d) (v : Choices d h) {x : Point d} (hx : x ∈ core 0 1) :
    |f (redraw h ξ v) x - f ξ x| ≤ error f h :=
  le_csSup (values_bdd hf h) ⟨ξ,v,x,hx,rfl⟩

lemma error_nonneg {f : Draw d → Point d → ℝ} (hf : Continuous (Function.uncurry f))
    (h : ℝ) : 0 ≤ error f h := by
  obtain ⟨u,hu⟩ := values_nonempty f h
  have hb := le_csSup (values_bdd hf h) hu
  obtain ⟨_,_,_,_,rfl⟩ := hu
  exact (abs_nonneg _).trans hb

theorem error_limit {f : Draw d → Point d → ℝ} (hf : Continuous (Function.uncurry f)) :
    Tendsto (error f) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K : Set (Draw d × Draw d × Point d) :=
    (univ ×ˢ univ ×ˢ core 0 1) ∩ {p | ε/2 ≤ |f p.1 p.2.2 - f p.2.1 p.2.2|}
  have hc : IsCompact K := by
    refine (isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const ?_)
    exact ((hf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
      (hf.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))).abs
  let U (i : Index d) : Set (Draw d × Draw d × Point d) := {p | p.1 i ≠ p.2.1 i}
  have ho (i : Index d) : IsOpen (U i) :=
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hs : K ⊆ ⋃ i, U i := by
    rintro ⟨ξ,ζ,x⟩ h
    have hu : ξ ≠ ζ := by
      intro he
      have hh : ε/2 ≤ |f ξ x - f ζ x| := h.2
      rw [he, sub_self,abs_zero] at hh
      linarith
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨s,hsub⟩ := hc.elim_finite_subcover U ho hs
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ s, i ∉ selected d {0} (dyadicScale h) :=
    (eventually_all_finset s).mpr (fun i _ => redraw_escape i)
  filter_upwards [he] with h hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (error_nonneg hf h)]
  refine lt_of_le_of_lt (b := ε/2) (csSup_le (values_nonempty f h) ?_) (half_lt_self hε)
  rintro _ ⟨ξ,v,x,hx,rfl⟩
  by_contra! hgt
  have hk : (redraw h ξ v,ξ,x) ∈ K := ⟨⟨mem_univ _,mem_univ _,hx⟩,hgt.le⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hsub hk)
  exact hu (redraw_outside h ξ v (hh i hi))

variable (G : Principal d (Draw d))

def δ (h : ℝ) := error G.F h

def η (h : ℝ) := error (fun ξ => partial₀ (G.F ξ)) h

lemma δ_nonneg (h : ℝ) : 0 ≤ δ G h := error_nonneg G.continuous h

lemma η_nonneg (h : ℝ) : 0 ≤ η G h :=
  error_nonneg (f := fun ξ => partial₀ (G.F ξ)) G.partial_cont h

theorem δ_limit : Tendsto (δ G) (𝓝[>] 0) (𝓝 0) := error_limit G.continuous

theorem η_limit : Tendsto (η G) (𝓝[>] 0) (𝓝 0) :=
  error_limit (f := fun ξ => partial₀ (G.F ξ)) G.partial_cont

lemma δ_bound (h : ℝ) (ξ : Draw d) (x : Point d) (hx : x ∈ core 0 1) (v : Choices d h) :
    |G.F (redraw h ξ v) x - G.F ξ x| ≤ δ G h :=
  error_bound G.continuous h ξ v hx

lemma η_bound (h : ℝ) (ξ : Draw d) (x : Point d) (hx : x ∈ core 0 1) (v : Choices d h) :
    |partial₀ (G.F (redraw h ξ v)) x - partial₀ (G.F ξ) x| ≤ η G h :=
  error_bound (f := fun ξ => partial₀ (G.F ξ)) G.partial_cont h ξ v hx

end BerryTabor.Cube
