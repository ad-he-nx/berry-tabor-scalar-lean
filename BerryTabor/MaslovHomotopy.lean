module

public import BerryTabor.MaslovAtlasTransport

@[expose] public section


/-!
# Invariance of the lattice index under a deformation of Gauss maps

Use the covering space on the product of the angle cover with the full
deformation parameter, then restrict to the two endpoints. This keeps
the same lattice map even when neither endpoint angle is normalized.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov

variable {X Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ] {T : Translations Λ X}

def Translations.trivialParameter (T : Translations Λ X) : Translations Λ (ℝ × X) where
  shift k x := (x.1,T.shift k x.2)
  continuous k := continuous_fst.prodMk ((T.continuous k).comp continuous_snd)
  zero x := Prod.ext rfl (T.zero x.2)
  add k l x := Prod.ext rfl (T.add k l x.2)

def Lift.slice {G : ℝ × X → Circle} (f : Lift T.trivialParameter G)
    (t : ℝ) {g : X → Circle} (hg : ∀ x, G (t,x) = g x) : Lift T g where
  arg x := f.arg (t,x)
  continuous := f.continuous.comp (continuous_const.prodMk continuous_id)
  projects x := (f.projects (t,x)).trans (hg x)
  index := f.index
  increment k x := f.increment k (t,x)

theorem index_homotopy [ContractibleSpace X] [LocallyPathConnectedSpace X]
    {g g' : X → Circle} (f : Lift T g) (f' : Lift T g')
    {G : ℝ × X → Circle} (hc : Continuous G)
    (hp : ∀ k t x, G (t,T.shift k x) = G (t,x))
    (h₀ : ∀ x, G (0,x) = g x) (h₁ : ∀ x, G (1,x) = g' x) :
    f.index = f'.index := by
  obtain ⟨F⟩ := has_lift T.trivialParameter hc (fun k u => hp k u.1 u.2)
  exact (f.index_unique (F.slice 0 h₀)).trans (Lift.index_unique (F.slice 1 h₁) f')

end BerryTabor.Canonical.Maslov
