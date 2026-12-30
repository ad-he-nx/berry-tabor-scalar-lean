module

public import BerryTabor.ConcentrationUnitMass
public import BerryTabor.RarePrincipalFull
public import BerryTabor.CubeAtlas

@[expose] public section


/-!
# A concrete tiling for each translated principal symbol

All geometry, scale bounds and clipping of the shifted lattice are performed
here. Every box sees the same frozen background z. The remaining term in
the level is exactly the affine term of the active chart.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

variable {n : ℕ} {a D h : ℝ} {Z : Type} [TopologicalSpace Z]

structure Valid (a D h : ℝ) : Prop extends Ready h where
  amp : Scale.A a h ≤ 1
  step : h ≤ Scale.A a h
  smallD : h*D ≤ Scale.A a h/2

theorem eventually_valid (ha : 0 < a) (D : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Valid a D h := by
  have ha' : Tendsto (Scale.A a) (𝓝[>] 0) (𝓝 0) := by
    unfold Scale.A
    simpa using Scale.amp_limit.const_mul a
  filter_upwards [eventually_ready,Scale.eventually_regular ha zero_lt_one zero_lt_one 0 D,
      ha'.eventually (gt_mem_nhds zero_lt_one)] with h hr hh hu
  obtain ⟨_,_,_,hs,hD,_⟩ := hh
  have hp : 0 < Scale.A a h := mul_pos ha (Probe.amplitude_pos _)
  rw [pow_one] at hs
  exact ⟨hr,le_of_lt hu,hs,by linarith⟩

variable (G : Principal (n+2) Z) (ha : 0 < a) (z : Z)
    (r : Valid a G.D h) (u : Shift (n+2))

def principalTiling : Tiling n (G.constants ha) h where
  Q := Q (n+2) h
  I := I (n+2) h
  active := active h u
  P := patches r.toReady u
  B q := G.block z (Cube.chart (n+2)) q.val.2
    (mul_pos ha (Probe.amplitude_pos _)) r.amp (subset r.toReady.pos q)
    (chart_core r.toReady.pos (fun _ hx => Cube.one hx) (fun _ hx => Cube.coord hx) q)
    (fun _ hx => Cube.coord hx)
  slope q := G.slope z (subset r.toReady.pos q)
  count := (count_mul (n+2) r.toReady.pos).le
  positive := r.positive
  width := r.toReady.width
  step := r.step
  small := r.smallD

lemma tiling_level (q : Q (n+2) h) (x : Point (n+2)) (v : Probe.CoeffVector (n+2)) :
    ((principalTiling G ha z r u).B q).level h x v =
      G.F z x + Scale.A a h * (Cube.chart (n+2)).affine q.val.2 v x :=
  G.block_level z (Cube.chart (n+2)) q.val.2
    (mul_pos ha (Probe.amplitude_pos _)) r.amp (subset r.toReady.pos q)
    (chart_core r.toReady.pos (fun _ hx => Cube.one hx) (fun _ hx => Cube.coord hx) q)
    (fun _ hx => Cube.coord hx) h x v

lemma model_level (q : Q (n+2) h) (i : I (n+2) h) (v : Probe.CoeffVector (n+2)) :
    (principalTiling G ha z r u).model.level q i v =
      G.F z (point h u i) +
        Scale.A a h * (Cube.chart (n+2)).affine q.val.2 v (point h u i) :=
  tiling_level G ha z r u q (point h u i) v

lemma region_core (q : Q (n+2) h) :
    (principalTiling G ha z r u).region q ⊆ core (lo q) (side h) :=
  (patch r.toReady u q).region_subset

lemma tiling_disjoint :
    Pairwise (Function.onFun Disjoint (principalTiling G ha z r u).region) := by
  intro q q' hne
  exact (disjoint (d := n+2) r.toReady.pos hne).mono
    (region_core G ha z r u q) (region_core G ha z r u q')

lemma tiling_subset : (principalTiling G ha z r u).union ⊆ core 0 1 :=
  Set.iUnion_subset fun q => (region_core G ha z r u q).trans (subset r.toReady.pos q)

end BerryTabor.Rare.Box.UnitGrid
