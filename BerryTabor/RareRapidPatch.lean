module

public import BerryTabor.RareRapidMicrolocal
public import BerryTabor.RareRapidSeparate

@[expose] public section


/-!
# Local transport on a single action chart

The compact patch may have several components. One local quantization
and one uniformly bounded intertwiner work on the patch. Unitarity
there implies orthogonality for all disjointly supported multiplier
cutoffs in the same patch.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol IntegralActions

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y}

abbrev Coefficients (d : ℕ) := ℕ → Modes Unit (Space d) (lattice d)

def multiplierCut (θ : Offset d) (χ : Space d → ℝ) : Family (Operator d) :=
  diagonal θ (fun _ => χ)

structure TestCut (D : Set (Space d)) where
  χ : Space d → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  inside : tsupport χ ⊆ D

namespace TestCut

variable {D : Set (Space d)} (a b : TestCut D) (θ : Offset d)

def A := multiplierCut θ a.χ

theorem nice : Nice (Symbol.principal (fun _ : Unit => a.χ) (lattice d)) :=
  Nice.principal _ (fun _ => a.smooth) (fun _ => a.compact)

theorem bound : Remainder 0 (a.A θ) := Toroidal.quant_bound θ a.nice

theorem on_mode (h : ℝ) (i : Unit) (k : lattice d) :
    a.A θ h (e i k) = (a.χ (h • ((k : Space d) + θ h i)) : ℂ) • e i k :=
  Weyl.principal_diag θ a.nice h i k

theorem selfAdjoint (h : ℝ) : ContinuousLinearMap.adjoint (a.A θ h) = a.A θ h := by
  let u := Symbol.principal (fun _ : Unit => a.χ) (lattice d)
  have he : Toroidal.adj u = u := by
    funext j x k
    by_cases hk : k = 0 <;> simp [u,Toroidal.adj,Symbol.principal,neg_eq_zero,hk]
  change star (quant θ h u) = quant θ h u
  rw [RapidModes.quant_star θ h a.nice.rapidModes,he]

theorem absorb (he : ∀ x ∈ tsupport b.χ, a.χ x = 1) (h : ℝ) :
    (a.A θ h).comp (b.A θ h) = b.A θ h := by
  apply ext_basis
  intro i k
  rw [ContinuousLinearMap.comp_apply,b.on_mode,map_smul,a.on_mode]
  by_cases hx : h • ((k : Space d) + θ h i) ∈ tsupport b.χ
  · rw [he _ hx,Complex.ofReal_one,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_smul,zero_smul]

theorem orthogonal (hd : Disjoint (tsupport a.χ) (tsupport b.χ)) (h : ℝ) :
    (ContinuousLinearMap.adjoint (a.A θ h)).comp (b.A θ h) = 0 := by
  rw [a.selfAdjoint]
  apply ext_basis
  intro i k
  rw [ContinuousLinearMap.comp_apply,b.on_mode,map_smul,a.on_mode]
  by_cases hx : h • ((k : Space d) + θ h i) ∈ tsupport b.χ
  · rw [image_eq_zero_of_notMem_tsupport (show _ ∉ tsupport a.χ from
        fun hy => disjoint_left.mp hd hy hx),Complex.ofReal_zero,zero_smul,smul_zero]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_smul]
    rfl

theorem enclose (hD : IsOpen D) :
    ∃ c : TestCut D, (∀ x ∈ tsupport a.χ, c.χ x = 1) ∧ (∀ x ∈ tsupport b.χ, c.χ x = 1) := by
  obtain ⟨χ,hs,hc,hin,hn⟩ := smooth_smaller (IsCompact.union a.compact b.compact)
    (U := D) (fun _ hx => hD.mem_nhds (hx.elim (fun h => a.inside h) (fun h => b.inside h)))
  exact ⟨⟨χ,hs,hc,hin⟩,fun _ hx => (hn _ (.inl hx)).eq_of_nhds,
    fun _ hx => (hn _ (.inr hx)).eq_of_nhds⟩

end TestCut

structure PatchMap (P : ℝ → Y →ₗ.[ℂ] Y) (K : Set (Space d)) (g : Coefficients d) where
  D : Set (Space d)
  opened : IsOpen D
  collar : K ⊆ D
  θ : Offset d
  U : ℝ → State d →L[ℂ] Y
  q : Coefficients d
  rapid : ∀ i, RapidModes (q i)
  germ : ∀ x ∈ K, ∀ i < order d, AgreeAt () () x (q i) (g i)
  estimate : ∀ a : TestCut D, MapEstimate d P (expand θ (order d) q) (a.A θ) U

namespace PatchMap

variable {K : Set (Space d)} {g : Coefficients d} (M : PatchMap P K g)

theorem separate (a b : TestCut M.D) (hd : Disjoint (tsupport a.χ) (tsupport b.χ)) :
    Remainder (d+1) (Overlap M.U M.U (a.A M.θ) (b.A M.θ)) := by
  obtain ⟨c,ha,hb⟩ := a.enclose b M.opened
  exact (M.estimate c).separate (a.bound M.θ) (b.bound M.θ)
    (c.absorb a M.θ ha) (c.absorb b M.θ hb) (a.orthogonal b M.θ hd)

end PatchMap
end BerryTabor.Toroidal.RapidModes
