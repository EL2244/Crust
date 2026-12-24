import PlantedXor.Scheme.Correctness

/-!
# A variant of the scheme in which Alice recovers Bob's secret

Bob sends the noisy sum of his secret columns of a taller array. It has the `J` uniform rows of Section 2, one uniform row
for each bit of a *seed* that he wants to send, and a *block* of `J` extra rows for each bit of a *tag*. Row `c` of a block
is one of Alice's noisy sums with the identity added in column `c`, so it encrypts bit `c` of Bob's own secret.

Any one block therefore gives Alice his secret. She can then read the seed and check that all the noise has low rank. As
the check is the same whichever block she uses, it does not matter for which blocks she has the keys. The public key has
two blocks for each position of the tag, and the tag selects one of them, as in the scheme of Rosen and Segev.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

/-- The sizes of Section 2. A seed has `t * t` bits, and a tag has `t` more. -/
structure Shape where
  (n J t r : ℕ)

namespace Shape
variable (S : Shape)

abbrev Row : Type := Fin S.J → Square S.n
abbrev Seed : Type := Fin S.t × Fin S.t → F2
abbrev Tag : Type := Str (S.t * S.t + S.t)
/-- An extra row: a position in the tag, and a column. -/
abbrev Extra : Type := Fin (S.t * S.t + S.t) × Fin S.J
abbrev Rows : Type := (Fin S.J ⊕ S.Extra) ⊕ Fin S.t × Fin S.t
/-- The square array, two versions of each extra row, and the rows for the seed. -/
abbrev PublicRows : Type := (Fin S.J → S.Row) × (S.Extra → F2 → S.Row) × (Fin S.t × Fin S.t → S.Row)
/-- Alice's secret for each extra row. -/
abbrev Trapdoors : Type := S.Extra → F2 → Str S.J
abbrev Sealed : Type := S.Rows → Square S.n

/-- One of Alice's noisy sums, with its secret. -/
def keyRow (secret : Law (Str S.J)) (T : Fin S.J → S.Row) : Law (S.Row × Str S.J) :=
  secret.bind fun z => (noisySum S.r T z).map fun row => (row, z)

def keys (secret : Law (Str S.J)) : Law (S.PublicRows × S.Trapdoors) :=
  (unif (Fin S.J → S.Row)).bind fun T => (((S.keyRow secret T).iid F2).iid S.Extra).bind fun B =>
    (unif (Fin S.t × Fin S.t → S.Row)).map fun U => ((T, fun p b => (B p b).1, U), fun p b => (B p b).2)

/-- The array with the square part `T`, the extra rows `B` and the rows `U` for the seed. -/
def stack (T : Fin S.J → S.Row) (B : S.Extra → S.Row) (U : Fin S.t × Fin S.t → S.Row) (ρ : S.Rows) : S.Row :=
  Sum.elim (Sum.elim T fun p => B p + Pi.single p.2 1) U ρ

/-- The array that a tag selects. -/
def array (pk : S.PublicRows) (τ : S.Tag) : S.Rows → S.Row := S.stack pk.1 (fun p => pk.2.1 p (τ p.1)) pk.2.2

/-- Each bit of the seed is a message, in its own row. -/
def message (x : S.Seed) (ρ : S.Rows) : Square S.n := Sum.elim (fun _ => 0) (fun i => x i • 1) ρ

/-- The noisy sum of secret columns. -/
def columnSum (secret : Law (Str S.J)) (A : S.Rows → S.Row) : Law S.Sealed :=
  secret.bind fun z' => ((noise S.n S.r).iid S.Rows).map fun E ρ => ∑ j, z' j • A ρ j + E ρ

/-- Bob's encryption of the seed `x` under the tag `τ`. -/
def sealSeed (secret : Law (Str S.J)) (pk : S.PublicRows) (τ : S.Tag) (x : S.Seed) : Law S.Sealed :=
  (S.columnSum secret (S.array pk τ)).map fun column => column + S.message x

/-- `C` is an encryption of `x` with the secret `z'`, as far as anyone can tell. -/
def Valid (pk : S.PublicRows) (τ : S.Tag) (C : S.Sealed) (z' : Str S.J) (x : S.Seed) : Prop :=
  hammingNorm z' ≤ S.t ∧ ∀ ρ, (C ρ - ∑ j, z' j • S.array pk τ ρ j - S.message x ρ).rank ≤ S.r

/-- Decryption of Section 2 reads a bit from a rank. -/
def readBit (A : Square S.n) : F2 := if 2 * A.rank < S.n then 0 else 1

/-- Bob's secret, according to block `k`. -/
def readSecret (Z : S.Trapdoors) (τ : S.Tag) (C : S.Sealed) (k : Fin (S.t * S.t + S.t)) : Str S.J :=
  fun c => S.readBit (C (.inl (.inr (k, c))) + ∑ i, Z (k, c) (τ k) i • C (.inl (.inl i)))

/-- The seed, given Bob's secret. -/
def readSeed (pk : S.PublicRows) (C : S.Sealed) (z' : Str S.J) : S.Seed :=
  fun i => S.readBit (C (.inr i) - ∑ j, z' j • pk.2.2 i j)

open Classical in
/-- Alice tries each block, and accepts the first result that passes the check. -/
def openSeed (pk : S.PublicRows) (Z : S.Trapdoors) (τ : S.Tag) (C : S.Sealed) : Option S.Seed :=
  (List.ofFn fun k => S.readSecret Z τ C k).findSome? fun z' =>
    if S.Valid pk τ C z' (S.readSeed pk C z') then some (S.readSeed pk C z') else none

/-- `Z` holds the right secrets for version `b` of block `k`. -/
def Opens (pk : S.PublicRows) (Z : S.Trapdoors) (k : Fin (S.t * S.t + S.t)) (b : F2) : Prop :=
  ∀ c, hammingNorm (Z (k, c) b) ≤ S.t ∧ ∀ j, (pk.2.1 (k, c) b j - ∑ i, Z (k, c) b i • pk.1 i j).rank ≤ S.r

variable {S} {secret : Law (Str S.J)} {pk : S.PublicRows} {Z : S.Trapdoors} {τ : S.Tag} {C : S.Sealed} {z' : Str S.J}
  {x : S.Seed} {k : Fin (S.t * S.t + S.t)}

theorem opens_of_mem_keys (light : ∀ z ∈ secret.support, hammingNorm z ≤ S.t) {keys} (mem : keys ∈ (S.keys secret).support)
    (k b) : S.Opens keys.1 keys.2 k b := by
  simp only [Shape.keys, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨T, -, B, hB, U, -, rfl⟩ := mem
  intro c
  have mem := Law.mem_support_pi.1 (Law.mem_support_pi.1 hB (k, c)) b
  simp only [keyRow, noisySum, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨z, hz, _, ⟨E, hE, rfl⟩, eq⟩ := mem
  simp only [← eq, add_sub_cancel_left]
  exact ⟨light z hz, fun j => rank_le_of_mem_noise (Law.mem_support_pi.1 hE j)⟩

theorem valid_of_mem_sealSeed (light : ∀ z ∈ secret.support, hammingNorm z ≤ S.t)
    (mem : C ∈ (S.sealSeed secret pk τ x).support) : ∃ z', S.Valid pk τ C z' x := by
  simp only [sealSeed, columnSum, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨_, ⟨z', hz', E, hE, rfl⟩, rfl⟩ := mem
  refine ⟨z', light z' hz', fun ρ => le_of_eq_of_le (congrArg _ ?_) (rank_le_of_mem_noise (Law.mem_support_pi.1 hE ρ))⟩
  simp only [Pi.add_apply]
  abel

/-- Any block for which Alice has the secrets gives her Bob's secret. -/
theorem Valid.readSecret_eq (low : (4 * S.t + 2) * S.r < S.n) (h : S.Valid pk τ C z' x) (opens : S.Opens pk Z k (τ k)) :
    S.readSecret Z τ C k = z' := by
  refine funext fun c => decrypts (T := pk.1) (row := pk.2.1 (k, c) (τ k)) low (opens c).1 h.1 (opens c).2 ?_ fun i => ?_
  · simpa [array, stack, message, sum_add_distrib, Pi.single_apply, sub_sub] using h.2 (.inl (.inr (k, c)))
  · simpa [array, stack, message] using h.2 (.inl (.inl i))

theorem Valid.readSeed_eq (low : (4 * S.t + 2) * S.r < S.n) (h : S.Valid pk τ C z' x) : S.readSeed pk C z' = x := by
  funext i
  have small : (C (.inr i) - ∑ j, z' j • pk.2.2 i j - x i • 1).rank ≤ S.r := h.2 (.inr i)
  have read := read_message (n := S.n) (lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_left 2 _) small) low) (x i)
  rwa [add_sub_cancel] at read

/-- **Opening does not depend on the keys,** as long as Alice has them for one of the blocks that the tag selects. -/
theorem openSeed_eq_some (low : (4 * S.t + 2) * S.r < S.n) (opens : S.Opens pk Z k (τ k)) :
    S.openSeed pk Z τ C = some x ↔ ∃ z', S.Valid pk τ C z' x := by
  have sound {y} (eq : S.openSeed pk Z τ C = some y) : ∃ z', S.Valid pk τ C z' y := by
    obtain ⟨z', -, eq⟩ := List.exists_of_findSome?_eq_some eq
    split_ifs at eq with valid
    exact ⟨z', Option.some.inj eq ▸ valid⟩
  refine ⟨sound, fun ⟨z', valid⟩ => ?_⟩
  cases eq : S.openSeed pk Z τ C with
  | none =>
    have fails := List.findSome?_eq_none_iff.1 eq z' (List.mem_ofFn.2 ⟨k, valid.readSecret_eq low opens⟩)
    rw [valid.readSeed_eq low, ite_eq_left valid] at fails
    exact fails.symm
  | some y =>
    obtain ⟨z'', valid'⟩ := sound eq
    rw [← valid.readSeed_eq low, ← valid'.readSeed_eq low, ← valid.readSecret_eq low opens, ← valid'.readSecret_eq low opens]

end Shape
end PlantedXor
