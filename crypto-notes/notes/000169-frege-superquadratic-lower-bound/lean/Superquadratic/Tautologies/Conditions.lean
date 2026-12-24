import Superquadratic.Definitions.Cylinder
/-!
# Definition 7.1 in words

An assignment describes seven tables and a set of tiles in each bucket. Here the constraints are stated as conditions on
these; `Meaning.lean` shows that the formulas say the same.
-/
namespace Superquadratic

instance : Fintype Part := derive_fintype% _
instance : Fintype Corner := derive_fintype% _

/-- A truth value as a bit. -/
def toBit (c : Bool) : Bit := if c then 1 else 0

@[simp] theorem toBit_decide : ∀ a : Bit, toBit (decide (a = 1)) = a := by decide
@[simp] theorem toBit_inj : ∀ {c c' : Bool}, toBit c = toBit c' ↔ c = c' := by decide

variable [Parameters]

abbrev Label := Part → Word
abbrev Tile := TileOf Bit
/-- Table t belongs to zone 2t. -/
abbrev Tables := Fin 7 → Index → Word

/-- The word T_z[j], which is zero if z is odd. -/
def entry (T : Tables) (z : Zone) (j : Index) : Word := if z.val % 2 = 0 then T ⟨z / 2, by omega⟩ j else 0

/-- (Tables): no seven entries, one from each table, sum to zero. -/
def Legal (T : Tables) : Prop := ∀ j : Fin 7 → Index, ∑ t, T t (j t) ≠ 0

/-- The constraint for the site x and the address a, where `S B` is the set of tiles that lie in the bucket B. -/
structure Conditions (T : Tables) (S : Bucket → Set Tile) (x : Site) (a : Address) : Prop where
  at_address : ∀ ℓ ≤ 14 * μ, ∀ θ ∈ S ⟨x, ℓ, a⟩, address ℓ θ = a
  passed_on : ∀ ℓ < 14 * μ, ∀ θ ∈ S ⟨x, ℓ, a⟩, θ ∈ S ⟨x, ℓ + 1, a⟩ ∨ θ ∈ S ⟨x, ℓ + 1, toggle ℓ a⟩
  up : ∀ θ ∈ S ⟨x, 7 * μ, a⟩, ∃ ϑ ∈ S ⟨x.up, 0, a⟩, ϑ .here = θ .up ∧ ϑ .right = θ .diagonal
  side : ∀ θ ∈ S ⟨x, 14 * μ, a⟩, ∀ ϑ ∈ S ⟨x.right, 0, a⟩, ϑ .here = θ .right → ϑ .up = θ .diagonal
  sum : ∀ θ ∈ S ⟨x, 0, a⟩, θ .up .f = θ .here .f + θ .here .g + θ .right .g
  top : x.height.val = H → ∀ θ ∈ S ⟨x, 0, a⟩,
    θ .here .f = if x = topMiddle x.zone then entry T x.zone (firstBits a) else 0
  bottom : x.height.val = 0 → ∃ θ ∈ S ⟨x, 0, 0⟩, θ .here = 0 ∧ θ .right = 0

/-- The tables that an assignment describes. -/
def tablesOf (v : Variable → Bool) : Tables := fun t j k => toBit (v (.table t j k))

/-- The tiles that lie in a bucket under an assignment. -/
def stored (v : Variable → Bool) (B : Bucket) : Set Tile :=
  {θ | ∃ p, v (.occupied B p) = true ∧ (fun c part k => toBit (v (.tile B p c part k))) = θ}

/-- The bucket that a variable describes. The variables of the tables have none. -/
@[simp] def Variable.bucket : Variable → Option Bucket
  | .table .. => none
  | .occupied B _ | .tile B .. => some B

/-- The variable describes a bucket of the site x. -/
def Variable.BelongsTo (v : Variable) (x : Site) : Prop := ∃ B, v.bucket = some B ∧ B.site = x

/-- The address that an identifier points to is its prefix of 7μ bits. -/
def pointer (X : Word) : Address := Fin.take (7 * μ) (by omega) X

theorem address_zero (θ : Tile) : address 0 θ = pointer (θ .here .id) := by
  funext k; rw [address, ite_eq_left k.val.zero_le]; rfl

theorem address_middle (θ : Tile) : address (7 * μ) θ = pointer (θ .up .id) := by
  funext k; rw [address, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

theorem address_last (θ : Tile) {ℓ : ℕ} (h : 14 * μ ≤ ℓ) : address ℓ θ = pointer (θ .right .id) := by
  funext k; rw [address, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

end Superquadratic
