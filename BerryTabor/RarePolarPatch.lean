module

public import BerryTabor.RarePolarLocalization
public import BerryTabor.RarePolarSeries
public import BerryTabor.RarePolarEgorov

@[expose] public section


/-!
# Preliminary charts and normalized local quantization

The unnormalized input consists of expansions for the two graph
compressions and microlocal ellipticity on a larger cutoff. Only the
leading coefficient of the Gram expansion is fixed on the collar.
All lower coefficients of both expansions are free, subject to the
specified germs on the compact patch.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal.RapidModes
open Toroidal (State Offset Operator)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K : ℕ} {S : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {p q : Series d}

def truncate (K : ℕ) (p : Series d) : Series d :=
  fun i => if i < K then p i else 0

def raw (p q : Series d) :=
  compress (order d) (truncate (order d) p) (truncate (order d) q)

structure Chart (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d)) (p q : Series d) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  θ : Offset d
  A : Map (State d) Y
  L : Map (State d) Y
  graph : Graph P A L
  g : Series d
  c : Series d
  gram : Represents θ (order d) (pair A A) g
  energy : Represents θ (order d) (pair A L) c
  principal : UnitOn g D
  gram_germ : ∀ x ∈ S, ∀ i < order d, AgreeAt () () x (g i) (p i)
  energy_germ : ∀ x ∈ S, ∀ i < order d, AgreeAt () () x (c i) (q i)
  elliptic : ∀ a : TestCut D, ∃ b : TestCut D, Covers b a ∧ Elliptic (order d) A L (b.A θ)

theorem agree_truncate {θ : Offset d} {T : Family (Operator d)} (h : Represents θ K T p)
    {x} (he : ∀ i < K, AgreeAt () () x (p i) (q i)) :
    SeqAgreeAt () () x p (truncate K q) := by
  intro i
  rw [truncate]
  split
  · exact he _ (by assumption)
  rw [h.trunc i (by omega)]
  exact EventuallyEq.rfl

namespace Chart

variable (M : Chart P S p q)

theorem estimate (a : TestCut M.D) :
    EgorovEstimate d P (Toroidal.expand M.θ (order d) (compress (order d) M.g M.c))
      (a.A M.θ) (corrected (order d) M.A) := by
  obtain ⟨b,hb,he⟩ := M.elliptic a
  have hn := normalize_rep M.gram (order d)
  have hc := compress_rep M.gram M.energy
  have ha := cut_rep M.θ (order d) a
  have hu : UnitOn M.g (tsupport a.χ) := fun x hx => M.principal x (a.inside hx)
  have hs := cut_support (order d) a
  have hK : 0 < order d := by unfold order; omega
  exact conjugation M.graph he (a.bound M.θ) M.gram.bounded M.energy.bounded hc.error
    (polar_residual M.gram ha hu hs)
    (word_localized hK hb hn)
    (word_localized hK hb (hn.mul hc))
    (polar_residual M.gram ((M.energy.mul hn).mul ha) hu (hs.mul _ _))

theorem germ (x : Space d) (hx : x ∈ S) :
    SeqAgreeAt () () x (compress (order d) M.g M.c) (raw p q) :=
  compress_agree (agree_truncate M.gram (M.gram_germ x hx))
    (agree_truncate M.energy (M.energy_germ x hx)) _

def normalized : PatchMap P S (raw p q) where
  D := M.D
  opened := M.opened
  collar := M.collar
  θ := M.θ
  U := corrected (order d) M.A
  q := compress (order d) M.g M.c
  rapid := (compress_rep M.gram M.energy).nice
  germ x hx i _ := M.germ x hx i
  estimate a := (M.estimate a).comparison (a.bound M.θ)

end Chart
end BerryTabor.Polar
