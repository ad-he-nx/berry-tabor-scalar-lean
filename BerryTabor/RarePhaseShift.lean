module

public import BerryTabor.RarePhaseSum
public import BerryTabor.RareCriticalLocal

@[expose] public section


/-!
# Exact translation of smooth graph amplitudes

The incoming action is shifted by h k. The Weyl symbol is evaluated
halfway to the shifted action. On the common support, the original
and midpoint actions control both the incoming action and the full
translation, so a single fixed compact cutoff suffices at all k.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal

abbrev Arg (E : Type) (d : ℕ) := ℝ × E × Space d
abbrev Long (E : Type) (d : ℕ) := Arg E d × Space d

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {D : Set (Space d)} {φ : E × Space d → ℝ} {a : Arg E d → ℂ}

def source (z : Long E d) : Arg E d := (z.1.1,z.1.2.1,z.1.2.2 + z.2)

def midway : Long E d →L[ℝ] Space d :=
  ((ContinuousLinearMap.snd ℝ E (Space d)).comp (ContinuousLinearMap.snd ℝ ℝ _)).comp
    (ContinuousLinearMap.fst ℝ _ _) + (1/2:ℝ) • (ContinuousLinearMap.snd ℝ _ _)

def restore (z : Long E d) : Long E d :=
  ((z.1.1,z.1.2.1,(2:ℝ) • z.2 - z.1.2.2),(2:ℝ) • (z.1.2.2-z.2))

theorem restore_source (z : Long E d) : restore (source z,midway z) = z := by
  have he : midway z = z.1.2.2 + (1/2:ℝ) • z.2 := rfl
  rw [he]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · dsimp [source,restore]
    module
  · dsimp [source,restore]
    module

def slide (k : lattice d) : Arg E d →L[ℝ] Long E d :=
  (ContinuousLinearMap.id ℝ _).prod ((ContinuousLinearMap.fst ℝ ℝ _).smulRight (k : Space d))

theorem slide_bound (k : lattice d) : ‖slide (E := E) k‖ ≤ 1*(1+‖k‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(x,x.1 • (k : Space d))‖ ≤ _
  rw [Prod.norm_def,norm_smul,one_mul,add_mul,one_mul]
  have hx : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  change max ‖x‖ (‖x.1‖ * ‖k‖) ≤ _
  exact max_le (le_add_of_nonneg_right (by positivity))
    ((mul_le_mul_of_nonneg_right hx (norm_nonneg k)).trans
      (by rw [mul_comm]; exact le_add_of_nonneg_left (norm_nonneg _)))

def increment (φ : E × Space d → ℝ) :=
  Hadamard.quotient (fun z : Long E d => φ (source z).2)

def summand (φ : E × Space d → ℝ) (a : Arg E d → ℂ) (b : Polar.Factor D)
    (k : lattice d) (p : Arg E d) : ℂ :=
  oscillation (increment φ) k (slide k p) *
    (a (source (slide k p)) * b.harmonics () (midway (slide k p)) k)

def shifted (φ : E × Space d → ℝ) (a : Arg E d → ℂ) (b : Polar.Factor D)
    (p : Arg E d) := ∑' k, summand φ a b k p

theorem support_set (ha : HasCompactSupport a) (b : Polar.Factor D) :
    ∃ K : Set (Long E d), IsCompact K ∧ ∀ z ∉ K, ∀ k,
      a (source z) * b.harmonics () (midway z) k = 0 := by
  obtain ⟨S,hS,hb⟩ := b.uniform ()
  have hc : Continuous (restore (E := E) (d := d)) := by unfold restore; fun_prop
  refine ⟨_,((show IsCompact (tsupport a) from ha).prod hS).image hc,fun z hz k => ?_⟩
  by_cases h : source z ∈ tsupport a
  · have hm : midway z ∉ S := fun hn => hz ⟨(source z,midway z),⟨h,hn⟩,restore_source z⟩
    rw [hb k _ hm,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

theorem shifted_compact (ha : HasCompactSupport a) (φ : E × Space d → ℝ) (b : Polar.Factor D) :
    HasCompactSupport (shifted φ a b) := by
  obtain ⟨K,hK,hs⟩ := support_set ha b
  refine HasCompactSupport.intro (hK.image continuous_fst) ?_
  intro p hp
  refine (tsum_congr (g := fun _ => 0) fun k => ?_).trans tsum_zero
  rw [summand,hs _ (fun h => hp ⟨slide k p,h,rfl⟩),mul_zero]

theorem shift_phase (hφ : ContDiff ℝ ∞ φ) (k : lattice d) (p : Arg E d) :
    p.1 * increment φ (slide k p) k =
      φ (p.2.1,p.2.2+p.1 • (k:Space d)) - φ p.2 := by
  let f (z : Long E d) := φ (source z).2
  have hf : ContDiff ℝ ∞ f := hφ.comp (by unfold source; fun_prop)
  have he := Hadamard.quotient_eq hf p (p.1 • (k : Space d))
  rw [map_smul,smul_eq_mul] at he
  change p.1 * Hadamard.quotient f (p,p.1 • (k:Space d)) k = _
  rw [he]
  simp [f,source]

variable [FiniteDimensional ℝ E]

theorem summand_fast (hφ : ContDiff ℝ ∞ φ) (hs : ContDiff ℝ ∞ a)
    (ha : HasCompactSupport a) (b : Polar.Factor D) : Fast (summand φ a b) := by
  obtain ⟨K,hK,h⟩ := support_set ha b
  obtain ⟨χ,hχ,hc,_,he⟩ := Critical.smooth_mask hK (U := univ) (fun _ _ => univ_mem)
  let A (z : Long E d) := χ z • a (source z)
  let G (z : Long E d) := χ z • increment φ z
  have hs' : ContDiff ℝ ∞ A := hχ.smul (hs.comp (by unfold source; fun_prop))
  have hg : ContDiff ℝ ∞ G :=
    hχ.smul (Hadamard.quotient_smooth (hφ.comp (by unfold source; fun_prop)))
  have hca : HasCompactSupport A := hc.smul_right
  have hcg : HasCompactSupport G := hc.smul_right
  have ht := (((Fast.factor b).comp (midway (E := E))).scalar hs' hca).oscillate hg hcg
  have hu := ht.restrict (slide (E := E)) zero_le_one slide_bound
  convert hu using 1
  funext k p
  let z := slide k p
  change oscillation (increment φ) k z * (a (source z) * b.harmonics () (midway z) k) =
    oscillation G k z * (A z * b.harmonics () (midway z) k)
  by_cases hz : z ∈ K
  · have h1 : χ z = 1 := (he z hz).eq_of_nhds
    simp only [oscillation,G,A,h1,one_smul]
  · simp only [A,smul_mul_assoc,h z hz k,smul_zero,mul_zero]

end BerryTabor.PhaseShift
