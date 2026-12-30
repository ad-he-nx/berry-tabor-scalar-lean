module

public import BerryTabor.RareBlockSite

@[expose] public section


/-!
# A single model assembled from shifted cubical cores

All retained sites use the same coefficient law. Different cubes may have
different charts, shifts, lengths, amplitudes and smooth corrections.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box

/-- Constants common to a finite collection of charts. The lower scale is
a times the dyadic amplitude, the upper scale is at most b times this. -/
structure Constants where
  a : ℝ
  b : ℝ
  β : ℝ
  m : ℝ
  κ : ℝ
  D : ℝ
  V : ℝ
  a_pos : 0 < a
  b_nonneg : 0 ≤ b
  β_pos : 0 < β
  m_pos : 0 < m
  κ_pos : 0 < κ
  κ_le : κ ≤ 1
  D_nonneg : 0 ≤ D

def Constants.params (c : Constants) (n : ℕ) : Scale.Parameters where
  a := c.a
  β := c.β
  m := c.m
  κ := c.κ
  L := 2 * Probe.upper
  K := bound (n+2) c.b c.D
  D := c.D
  V := c.V
  a_pos := c.a_pos
  β_pos := c.β_pos
  m_pos := c.m_pos
  κ_pos := c.κ_pos
  κ_le := c.κ_le
  L_nonneg := mul_nonneg (by norm_num) Probe.upper_nonneg
  K_nonneg := bound_nonneg _ c.b_nonneg c.D_nonneg

def Constants.R (c : Constants) (n : ℕ) := bound (n+2) c.b c.D + c.D

lemma Constants.R_nonneg (c : Constants) (n : ℕ) : 0 ≤ c.R n :=
  add_nonneg (bound_nonneg _ c.b_nonneg c.D_nonneg) c.D_nonneg

/-- One shifted lattice family at one positive scale. The positive-scale
inequalities here are automatic for sufficiently small h. -/
structure Tiling (n : ℕ) (c : Constants) (h : ℝ) where
  Q : Type
  I : Type
  [fQ : Fintype Q]
  [fI : Fintype I]
  [decI : DecidableEq I]
  active : Q → Finset I
  P : Patches I Q active (n+2) h (Scale.width c.β h)
  B : ∀ q, Block (P.data q).x (P.side q) (Scale.A c.a h) c.b c.D c.κ
  slope : ∀ q, Slope (B q).H (P.data q).x (P.side q) c.m
  count : (Fintype.card Q : ℝ) * (3 * Scale.width c.β h)^(n+2) ≤ c.V
  positive : 0 < h
  width : h ≤ Scale.width c.β h
  step : h ≤ Scale.A c.a h
  small : h*c.D ≤ Scale.A c.a h/2

attribute [instance] Tiling.fQ Tiling.fI Tiling.decI

namespace Tiling

variable {n : ℕ} {c : Constants} {h : ℝ} (T : Tiling n c h)

def model : Model where
  Q := T.Q
  I := T.I
  U _ := Probe.CoeffVector (n+2)
  law _ := Probe.vectorLaw _
  active := T.active
  level q i := (T.B q).level h ((T.P.data q).point i)
  measurable q _ := ((T.B q).level_measurable h).of_uncurry_left

def grid : Scale.GridInput T.model n (c.params n) h where
  grid := T.P.lattice (fun q => (T.B q).H)
  active := rfl
  regular := T.P.regular _ T.positive T.slope
  cubes := T.count
  near q i hi := ae_of_all _ ((T.B q).near T.positive T.step ((T.P.data q).inside i hi))
  variation q i hi j hj _ := ae_of_all _ ((T.B q).variation T.positive T.step
    ((T.P.data q).inside i hi) ((T.P.data q).inside j hj))
  exposure q i hi j hj _ :=
    ⟨(T.B q).exposure h ((T.P.data q).inside i hi) ((T.P.data q).inside j hj)⟩

def field : T.model.SiteField h (Scale.A c.a h) Probe.upper Probe.lipschitz 1 (c.R n) where
  Z := Point (n+2)
  μ := volume
  cell q := (T.P.data q).clipped
  measurable q i _ := (T.P.data q).measurable i
  finite q i _ := (T.P.data q).finite i
  disjoint q := (T.P.data q).disjoint T.positive
  center q := (T.P.data q).point
  V _ := Probe.CoeffVector (n+2)
  ν _ := Probe.vectorLaw _
  w := Probe.weight
  x q := (T.B q).level h
  at_center _ _ _ := rfl
  site q := (T.B q).site T.positive T.small
  density_measurable q := (T.B q).density_measurable T.positive T.small
  diff := by
    intro q i hi z hz
    refine ae_of_all _ fun v u hu => ?_
    have he := (T.P.data q).point_distance T.positive.le hz
    rw [(T.B q).value _ _ _ v hu, (T.B q).value _ _ _ v hu]
    exact ((T.B q).distance T.positive T.step hz.2 ((T.P.data q).inside i hi) _).trans
      (mul_le_mul_of_nonneg_left he (c.R_nonneg n))
  jacobian := by
    intro q i hi z hz
    refine ae_of_all _ fun v u hu => ?_
    have he := (T.P.data q).point_distance T.positive.le hz
    exact ((T.B q).jacobian_distance T.positive T.small T.step hz.2
      ((T.P.data q).inside i hi) v hu).trans (mul_le_mul_of_nonneg_left he (c.R_nonneg n))

lemma joint : T.field.Joint := fun q => (T.B q).level_measurable h

end Tiling
end BerryTabor.Rare.Box
