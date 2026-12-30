module

public import BerryTabor.RarePolarCross
public import BerryTabor.RarePolarReality
public import BerryTabor.RareRapidAtlasMaps

@[expose] public section


/-!
# From preliminary quantizers to normalized charts

For different charts one tests the original graph quantizers on
slightly larger disjoint cutoff neighborhoods. No test on the
polynomially corrected quantizers appears in the hypotheses.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal.RapidModes

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d : ℕ} {S : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {p q : Series d}
    {ι X : Type*}

def symbol (p q : Series d) : Series d := fun i => hermitian (raw p q i)

def Chart.patch (M : Chart P S p q)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : PatchMap P S (symbol p q) where
  D := M.D
  opened := M.opened
  collar := M.collar
  θ := M.θ
  U := corrected (order d) M.A
  q := compress (order d) M.g M.c
  rapid := M.normalized.rapid
  germ x hx i _ := by
    have h := agree_hermitian (M.germ x hx i)
    rw [M.real hp i] at h
    exact h
  estimate := M.normalized.estimate

structure Charts (P : ℝ → Y →ₗ.[ℂ] Y) (O : ι → Set (Space d)) (g c : ι → Series d)
    (tube : ι → Set (Space d) → Set X) where
  chart : ∀ e : Patch O, Chart P e.K (g e.chart) (c e.chart)
  separated : ∀ e f : Patch O, e.chart ≠ f.chart →
    ∀ (a : TestCut (chart e).D) (b : TestCut (chart f).D),
      Disjoint (tube e.chart (tsupport a.χ)) (tube f.chart (tsupport b.χ)) →
      ∃ (a' : TestCut (chart e).D) (b' : TestCut (chart f).D), Covers a' a ∧ Covers b' b ∧
        Remainder (d+1) (Overlap (chart e).A (chart f).A (a'.A (chart e).θ) (b'.A (chart f).θ))

variable {O : ι → Set (Space d)} {g c : ι → Series d}
    {tube : ι → Set (Space d) → Set X}

def Charts.normalized (M : Charts P O g c tube)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) :
    ChartMaps P O (fun j => symbol (g j) (c j)) tube where
  localMap e := (M.chart e).patch hp
  cross e f h a b hd := by
    obtain ⟨a',b',ha,hb,hr⟩ := M.separated e f h a b hd
    have hK : 0 < order d := by unfold order; omega
    have hk : d+1 ≤ order d := by unfold order; omega
    have he := (M.chart e).gram
    have hf := (M.chart f).gram
    exact cross_corrected he.bounded hf.bounded (a.bound _) (b.bound _) (a'.bound _)
      ((word_localized hK ha (normalize_rep he (order d))).weaken hk)
      ((word_localized hK hb (normalize_rep hf (order d))).weaken hk) hr

end BerryTabor.Polar
