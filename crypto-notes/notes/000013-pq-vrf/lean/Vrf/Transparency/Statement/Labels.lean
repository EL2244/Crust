import Mathlib
/-! # Rotatable permutations: labels and rotations (Lemma 1)

The alternating VRF over any family `E` of permutations of a field of characteristic 2, and the AES form over any family of
permutations of a group of blocks in which addition is its own inverse. The input `u` is the hashed input in the first, and
the padded input in the second. -/
namespace Vrf.Transparency

/-! ## The alternating form -/
section Alternating
variable {K F : Type} [Field F]

/-- A generation: its parity, its key, and the pair `(α, β) = H(pk)` with `α` nonzero. -/
structure Gen (K F : Type) [Field F] where
  odd : Bool
  k : K
  α : Fˣ
  β : F

/-- The label of `u`: `E_k(αu + β)` in even generations, and `E_k⁻¹(αu + β)` in odd ones. -/
def label (E : K → Equiv.Perm F) (g : Gen K F) (u : F) : F :=
  if g.odd then (E g.k).symm (g.α * u + g.β) else E g.k (g.α * u + g.β)
/-- `γ = α_e/α_o`. -/
def gamma (o e : Gen K F) : F := e.α / o.α
/-- `δ = γβ_o + β_e`. -/
def delta (o e : Gen K F) : F := gamma o e * o.β + e.β
/-- What the circuit checks on the row of an odd label and an even label: `y_e = E_ke(γ·E_ko(y_o) + δ)`. -/
def Row (E : K → Equiv.Perm F) (o e : Gen K F) (yo ye : F) : Prop := ye = E e.k (gamma o e * E o.k yo + delta o e)
/-- The rotation from `g` to `g'` accepts the old label `y` with the new label `y'`. The parities differ, as the auditor checks,
and the row is read from the odd side. -/
def Rotates (E : K → Equiv.Perm F) (g g' : Gen K F) (y y' : F) : Prop :=
  g.odd ≠ g'.odd ∧ if g.odd then Row E g g' y y' else Row E g' g y' y
end Alternating

/-! ## The AES form -/
section Block
variable {K B : Type} [AddCommGroup B]

/-- A generation: its key and `β = H(seed)`. -/
structure BlockGen (K B : Type) where
  k : K
  β : B

/-- The label of the padded input `u` is `E_k(u + β)`. -/
def blockLabel (E : K → Equiv.Perm B) (g : BlockGen K B) (u : B) : B := E g.k (u + g.β)
/-- What the circuit checks: the two decryptions add up to `β + β'`. -/
def BlockRotates (E : K → Equiv.Perm B) (g g' : BlockGen K B) (y y' : B) : Prop :=
  (E g.k).symm y + (E g'.k).symm y' + (g.β + g'.β) = 0
end Block

/-! ## Claims -/

/-- Two labellings are bijections, and the relation `R` accepts exactly the pairs of an old and a new label of one input. -/
def Exact {U : Type} (L L' : U → U) (R : U → U → Prop) : Prop :=
  L.Bijective ∧ L'.Bijective ∧ ∀ y y', R y y' ↔ ∃ u, L u = y ∧ L' u = y'
/-- The conclusion of Lemma 1: on an accepted row `(y, y')`, `L u = y` exactly when `L' u = y'`. -/
def Keeps {U Y : Type} (L L' : U → Y) (R : Y → Y → Prop) : Prop := ∀ y y', R y y' → ∀ u, L u = y ↔ L' u = y'

/-- **Lemma 1, alternating form,** from odd to even and from even to odd. Honest rows pass, and no other rows. -/
def Lemma1 : Prop :=
  ∀ (K F : Type) [Field F] [CharP F 2] (E : K → Equiv.Perm F) (g g' : Gen K F), g.odd ≠ g'.odd →
    Keeps (label E g) (label E g') (Rotates E g g') ∧ Exact (label E g) (label E g') (Rotates E g g')
/-- **Lemma 1, AES form.** -/
def Lemma1Block : Prop :=
  ∀ (K B : Type) [AddCommGroup B], (∀ a : B, a + a = 0) → ∀ (E : K → Equiv.Perm B) (g g' : BlockGen K B),
    Keeps (blockLabel E g) (blockLabel E g') (BlockRotates E g g') ∧ Exact (blockLabel E g) (blockLabel E g') (BlockRotates E g g')

/-- The auditor's checks on the trees, seen as partial maps from labels to leaves: the old list is exactly the old tree's labels,
the new list is exactly the new tree's, and each row has one leaf on both sides. -/
structure SameLeaves {Y V : Type} (old new : Y → Option V) (rows : List (Y × Y)) : Prop where
  old_list : ∀ y, old y ≠ none ↔ y ∈ rows.map Prod.fst
  new_list : ∀ y, new y ≠ none ↔ y ∈ rows.map Prod.snd
  leaves : ∀ r ∈ rows, new r.2 = old r.1
/-- An audited rotation whose rows all pass gives each input the same entry, or none, before and after. Nothing is asked of the
old labels, which need not be labels of any input in use. -/
def Carries {U Y : Type} (L L' : U → Y) (R : Y → Y → Prop) : Prop :=
  ∀ (V : Type) (old new : Y → Option V) (rows : List (Y × Y)), SameLeaves old new rows → (∀ r ∈ rows, R r.1 r.2) →
    ∀ u, new (L' u) = old (L u)

/-- **A rotation preserves presence and absence,** alternating form, for names `x` hashed by any `H`. -/
def Presence : Prop :=
  ∀ (K F X : Type) [Field F] [CharP F 2] (E : K → Equiv.Perm F) (g g' : Gen K F) (H : X → F),
    Carries (label E g ∘ H) (label E g' ∘ H) (Rotates E g g')
/-- The same for the AES form, for names padded by any `pad`. -/
def PresenceBlock : Prop :=
  ∀ (K B X : Type) [AddCommGroup B], (∀ a : B, a + a = 0) → ∀ (E : K → Equiv.Perm B) (g g' : BlockGen K B) (pad : X → B),
    Carries (blockLabel E g ∘ pad) (blockLabel E g' ∘ pad) (BlockRotates E g g')
/-- Labels collide only if the hashed or padded inputs do, whatever the key. -/
def Distinct : Prop :=
  (∀ (K F : Type) [Field F] (E : K → Equiv.Perm F) (g : Gen K F), (label E g).Injective) ∧
  ∀ (K B : Type) [AddCommGroup B] (E : K → Equiv.Perm B) (g : BlockGen K B), (blockLabel E g).Injective

end Vrf.Transparency
