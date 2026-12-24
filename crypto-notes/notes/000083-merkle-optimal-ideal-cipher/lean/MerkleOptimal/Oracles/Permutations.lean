import Shared.LinearAlgebra.Estimates
import MerkleOptimal.Oracles.OnePermutation
import MerkleOptimal.Oracles.RandomOracle

/-!
# The entries of a random oracle and many permutations

The tables are independent of each other, so their probabilities multiply and their overlaps add up. Nothing here
depends on how the permutations are queried.
-/

noncomputable section
namespace MerkleOptimal
open Finset
open scoped Classical

/-- If each factor loses the fraction `y i`, then the product loses at most their sum. -/
theorem one_sub_sum_mul_prod_le {ι : Type} (s : Finset ι) {a b y : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hy : ∀ i, 0 ≤ y i) (h : ∀ i, (1 - y i) * a i ≤ b i) : (1 - ∑ i ∈ s, y i) * ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  have nonneg : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i _ => ha i
  obtain large | small := le_total 1 (∑ i ∈ s, y i)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 large) nonneg).trans (prod_nonneg fun i _ => hb i)
  have le_one i (mem : i ∈ s) : y i ≤ 1 := (single_le_sum (fun j _ => hy j) mem).trans small
  grw [Real.one_sub_sum_le_prod_one_sub s (fun i _ => hy i) le_one, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i mem => mul_nonneg (sub_nonneg.2 (le_one i mem)) (ha i)) fun i _ => h i

/-! ## Sorting queries and entries by key -/

section
variable {Key α : Type} {T : Key → Type}

/-- The key to which a query or an entry belongs, or `none` if it belongs to the random oracle. -/
def keyOf : α ⊕ (Σ κ, T κ) → Option Key
  | .inl _ => none
  | .inr z => some z.1

@[simp] theorem keyOf_inl (a : α) : keyOf (.inl a : α ⊕ Σ κ, T κ) = none := rfl
@[simp] theorem keyOf_inr (z : Σ κ, T κ) : keyOf (.inr z : α ⊕ Σ κ, T κ) = some z.1 := rfl

/-- The part of a set that belongs to the key `κ`. The part that belongs to the random oracle is `F.toLeft`. -/
def keyPart [∀ κ, Fintype (T κ)] (κ : Key) (F : Finset (α ⊕ Σ κ, T κ)) : Finset (T κ) := {b | .inr ⟨κ, b⟩ ∈ F}

variable {F : Finset (α ⊕ Σ κ, T κ)} {κ : Key}

@[simp] theorem mem_keyPart [∀ κ, Fintype (T κ)] {b : T κ} : b ∈ keyPart κ F ↔ .inr ⟨κ, b⟩ ∈ F := by simp [keyPart]

theorem card_keyPart [∀ κ, Fintype (T κ)] : #(keyPart κ F) = #{z ∈ F | keyOf z = some κ} := by
  refine card_bij (fun b _ => .inr ⟨κ, b⟩) (by simp) (by simp) ?_
  rintro (a | ⟨κ', b⟩) ofKey
  · simp at ofKey
  · obtain ⟨mem, rfl⟩ : .inr ⟨κ', b⟩ ∈ F ∧ κ' = κ := by simpa using ofKey
    exact ⟨b, mem_keyPart.2 mem, rfl⟩

theorem card_keyPart_le [∀ κ, Fintype (T κ)] (κ : Key) (F : Finset (α ⊕ Σ κ, T κ)) : #(keyPart κ F) ≤ #F :=
  card_keyPart.trans_le (card_filter_le _ _)

theorem card_eq_sum_keyPart [Fintype Key] [∀ κ, Fintype (T κ)] (F : Finset (α ⊕ Σ κ, T κ)) :
    #F = #{z ∈ F | keyOf z = none} + ∑ κ, #(keyPart κ F) := by
  rw [card_eq_sum_card_fiberwise (s := F) (f := keyOf) (t := univ) fun _ _ => mem_univ _]
  simp only [Fintype.sum_option, card_keyPart]

theorem sum_card_keyPart_le [Fintype Key] [∀ κ, Fintype (T κ)] (F : Finset (α ⊕ Σ κ, T κ)) : ∑ κ, #(keyPart κ F) ≤ #F :=
  (Nat.le_add_left _ _).trans (card_eq_sum_keyPart F).ge

theorem sum_ind_keyOf [∀ κ, Fintype (T κ)] : ∑ z ∈ F, 𝟙[keyOf z = some κ] = #(keyPart κ F) := by
  simpa [card_keyPart] using sum_mul_ind F (fun _ => 1) (keyOf · = some κ)

end

/-! ## The probability of a set of entries -/

/-- An entry `H x = y` of the random oracle, or an entry `π κ x = y` of a permutation. -/
abbrev Entry (X Y : Type) {Key : Type} (Block : Key → Type) := (X × Y) ⊕ Σ κ, Block κ × Block κ

/-- A function `H`, and a permutation `π κ` for each key. -/
abbrev Sample (X Y : Type) {Key : Type} (Block : Key → Type) := (X → Y) × ∀ κ, Equiv.Perm (Block κ)

variable {X Y Key : Type} {Block : Key → Type}

/-- The sample has this entry. -/
@[simp] def Holds (s : Sample X Y Block) : Entry X Y Block → Prop
  | .inl (x, y) => s.1 x = y
  | .inr ⟨κ, x, y⟩ => s.2 κ x = y

theorem keyPart_union [∀ κ, Fintype (Block κ)] (κ : Key) (F G : Finset (Entry X Y Block)) :
    keyPart κ (F ∪ G) = keyPart κ F ∪ keyPart κ G := by ext; simp

variable [Fintype X] [Fintype Key] [∀ κ, Fintype (Block κ)] (answer : X → Law Y)

variable (Block) in
/-- A random oracle, and independent uniform permutations. -/
def samples : Law (Sample X Y Block) := (Law.pi answer).prod (unif _)

/-- `Pr[H ⊇ F]`. -/
def prEntries (F : Finset (Entry X Y Block)) : ℝ := (samples Block answer).pr fun s => ∀ f ∈ F, Holds s f

/-- `Pr[H ⊇ F | H ⊇ P]`. -/
def prEntriesGiven (P F : Finset (Entry X Y Block)) : ℝ := prEntries answer (P ∪ F) / prEntries answer P

theorem prEntriesGiven_nonneg (P F : Finset (Entry X Y Block)) : 0 ≤ prEntriesGiven answer P F :=
  div_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)

variable {P F G : Finset (Entry X Y Block)}

theorem prEntries_eq (F : Finset (Entry X Y Block)) :
    prEntries answer F = prHash answer F.toLeft * ∏ κ, prPerm (keyPart κ F) := by
  simp only [prPerm, prHash]
  rw [← Law.pr_pi_forall, ← unif_pi, ← Law.pr_prod_and]
  exact Law.pr_congr _ fun s => by simp [Sigma.forall]

theorem prEntriesGiven_eq (P F : Finset (Entry X Y Block)) : prEntriesGiven answer P F =
    prHashGiven answer P.toLeft F.toLeft * ∏ κ, prPermGiven (keyPart κ P) (keyPart κ F) := by
  simp only [prEntriesGiven, prEntries_eq, prHashGiven, prPermGiven, toLeft_union, keyPart_union, prod_div_distrib,
    mul_div_mul_comm]

/-- Two sets of entries with no common point, plaintext or ciphertext are at least as likely as under independence. -/
theorem le_prEntriesGiven_union (P : Finset (Entry X Y Block)) (points : ∀ f ∈ F.toLeft, ∀ g ∈ G.toLeft, f.1 ≠ g.1)
    (blocks : ∀ κ, ∀ f ∈ keyPart κ F, ∀ g ∈ keyPart κ G, f.1 ≠ g.1 ∧ f.2 ≠ g.2) :
    prEntriesGiven answer P F * prEntriesGiven answer P G ≤ prEntriesGiven answer P (F ∪ G) := by
  simp only [prEntriesGiven_eq, toLeft_union, keyPart_union]
  rw [mul_mul_mul_comm, ← prHashGiven_union answer _ points, ← prod_mul_distrib]
  gcongr with κ
  exact le_prPermGiven_union _ (blocks κ)

/-- Two disjoint sets of entries are at most `1 / (1 - y)` times as likely as under independence, where each pair of
entries of one key adds `2 / N_κ` to `y`. Less than half of that key's table must be known. -/
theorem prEntriesGiven_union_le (different : Disjoint F G)
    (half : ∀ κ, (keyPart κ F).Nonempty → 2 * #(keyPart κ P) < Fintype.card (Block κ)) :
    (1 - ∑ κ, #(keyPart κ F) * #(keyPart κ G) * (2 / Fintype.card (Block κ) : ℝ)) * prEntriesGiven answer P (F ∪ G) ≤
      prEntriesGiven answer P F * prEntriesGiven answer P G := by
  have keys := one_sub_sum_mul_prod_le univ (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    fun κ => prPermGiven_union_le (G := keyPart κ G)
      (disjoint_left.2 fun _ hF hG => disjoint_left.1 different (mem_keyPart.1 hF) (mem_keyPart.1 hG)) (half κ)
  have hash := prHashGiven_union_le answer P.toLeft (F := F.toLeft) (G := G.toLeft)
    (disjoint_left.2 fun _ hF hG => disjoint_left.1 different (mem_toLeft.1 hF) (mem_toLeft.1 hG))
  simp only [prEntriesGiven_eq, toLeft_union, keyPart_union]
  grw [mul_left_comm, mul_mul_mul_comm, ← prod_mul_distrib, keys, hash]

end MerkleOptimal
