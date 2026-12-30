module

public import BerryTabor.CalibrationDensity

@[expose] public section


/-!
# Realization with two fixed columns

The physical integrand contains the two actual half-densities evaluated
at generally distinct arguments and the fixed phases of the two pieces.
The diagonal coefficient of the resulting angular output is exactly g.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations.Pair
open Set Filter Topology Stationary Maslov Maslov.Geometry Transport Transport.Inertia
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} {C : Configurations D J}
    {c : C.Choice} {S : C.Primitive} {i j : J} {a b : Cover D} {t s : ℝ}
    {L : Piece c S i a t} {R : Piece c S j b s} (T : Pair L R)

def packet (χ : Data d → ℝ) (g : E d × E d → ℂ) (u : Data d) :=
  χ u • (T.density u • g (T.overlap.readSource u))

def admissible : Set (Data d) :=
  T.overlap.safeSet ∩ {u | ContDiffAt ℝ ∞ T.density u}

theorem packet_smooth {χ : Data d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hi : tsupport χ ⊆ T.admissible) {g : E d × E d → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (T.packet χ g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u ∈ tsupport χ
  · have hd : ContDiffAt ℝ ∞ T.density u := (hi hu).2
    exact hχ.contDiffAt.smul (hd.smul (hg.contDiffAt.comp u (hi hu).1.2.1))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hu] with v hv
  rw [packet,image_eq_zero_of_notMem_tsupport hv,zero_smul]

def Realizes : Prop :=
  ∃ V ∈ 𝓝 T.x.val, ∃ χ : Data d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ T.admissible ∧
      χ =ᶠ[𝓝 T.overlap.base] 1 ∧
      ∀ g : E d × E d → ℂ, ContDiff ℝ ∞ g → tsupport g ⊆ V →
      ∃ B : AngularOutput d, (∀ x, B.b (diagPoint x) = g x) ∧
        ∀ h : ℝ, 0 < h → ∀ I J, c.sampled J h →
          T.weighted (T.packet χ g) h I J / (h:ℂ)^d = B.evaluate h I J

theorem realizes : T.Realizes := by
  let U := T.overlap
  obtain ⟨X,hX,m,hm,hformula⟩ := U.corrected_principal
  have hn : T.admissible ∈ 𝓝 U.base := inter_mem U.safe_near T.density_smooth
  obtain ⟨χ,hχ,hc,hi,h1⟩ := Critical.smooth_mask (isCompact_singleton (x := U.base))
    (U := T.admissible) (by intro x hx; rw [mem_singleton_iff.mp hx]; exact hn)
  have he : χ =ᶠ[𝓝 U.base] 1 := h1 _ rfl
  let V := X ∩ {x | χ (U.diagonalInput x) = 1 ∧
    T.density (U.diagonalInput x) = U.scaleDensity x ∧
    Function.Injective (fderiv ℝ U.F (U.q x))}
  have hv : V ∈ 𝓝 U.a := inter_mem hX ((U.data_tendsto.eventually he).and
    (T.density_near.and U.change.regular))
  refine ⟨V,hv,χ,hχ,hc,hi,he,fun g hg hs => ?_⟩
  let A := T.packet χ g
  have ha := T.packet_smooth hχ hi hg
  have hsub : tsupport A ⊆ tsupport χ := tsupport_smul_subset_left χ
    (fun u => T.density u • g (U.readSource u))
  have hin : tsupport A ⊆ U.principalRegion := fun _ hx => (hi (hsub hx)).1.1
  let z := c.common T.x
  refine ⟨U.correctedOutput z ha hin,?_,?_⟩
  · obtain ⟨hu,hz⟩ := hformula z A ha hin
    intro x
    by_cases hx : x ∈ X
    · have h : (U.correctedOutput z ha hin).b (diagPoint x) =
          m x • T.packet χ g (U.diagonalInput x) := hu x hx
      rw [h,packet,U.readSource_at,(hm x hx).1]
      by_cases hgx : x ∈ tsupport g
      · obtain ⟨hx₁,hx₂,hx₃⟩ := (hs hgx).2
        have h₀ : m x * U.scaleDensity x = 1 := density_cancels U.H.pos U.G.pos (hm x hx).2 hx₃
        rw [hx₁,hx₂,one_smul,smul_smul,h₀,one_smul]
      rw [image_eq_zero_of_notMem_tsupport hgx,smul_zero,smul_zero,smul_zero]
    have h : x ∉ tsupport g := fun hu => hx (hs hu).1
    rw [image_eq_zero_of_notMem_tsupport h]
    exact hz x hx
  · intro h hh I J hj
    rw [T.weighted_eq _ hh I J hj,U.corrected_eval z ha hin h hh I J,mul_div_assoc]
    rfl

end BerryTabor.Canonical.Calibration.Configurations.Pair
