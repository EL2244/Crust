import Superlinear.Universal.Descriptions
import Shared.LinearAlgebra.GrowthTactic

/-! # The universal sum (Proposition 8.4)

The universal sum reads from its input the descriptions of many invariant sums, and returns 1/2 plus their total on this
same input. Each of its terms involves only one of these sums, so it is not much larger than a single one of them.

| step                                  | file                           |
|---------------------------------------|--------------------------------|
| 1. Tseitin's transformation           | `Sums/Tseitin`                 |
| 2. copy constraints                   | `Sums/Cells`                   |
| the permutation network (Lemma 8.5)   | `Universal/PermutationNetwork` |
| applying its layers to an array       | `Universal/Fetching`           |
| 3. evaluation                         | `Universal/Simulation`         |
| 4. the descriptions go into the input | `Universal/Descriptions`       |
| 5. they are read back                 | `Universal/Descriptions`       |
| 5. the sum over an index              | here                           |

The paper states the proposition for the partition functions, scale by scale. We state it for the values, which is what
the diagonalization uses. The exponents of the parameters are smaller than the paper's. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Filter

namespace Universal
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {k r m d w chunk b s n : ℕ}

/-! ## Summing over an index -/

/-- Each word of the input is read as a list of `2 ^ b` entries of the type `E`. The sum ranges over one index that is
common to all sites, and each site selects this entry of its word. -/
theorem isArrayCount_sum_index {E : Type} [Strings E] [Fintype E] {count : (G → Word d × E) × Word w → ℝ}
    (h : IsArrayCount ((arrays _ _).prod (common _ _)) count s) (b : ℕ) :
    IsArrayCount ((arrays G (Word d)).prod (common G (Word w)))
      (fun x => ∑ i : Word b, count (fun a => (x.1 a, recode (Word b → E) (x.1 a) i), x.2))
      (s + 2 ^ b * (b + 2 * len E) + 3 * len E + Fintype.card G * (2 * b + 1) + b + 4) := by
  let A := ((arrays G (Word d)).prod (common G (Word w))).prod (common G (Word b))
  have given := h.comp (B := A.withArray E) (t := 0) (g := fun (((x, τ), _), entry) => (fun a => (x a, entry a), τ))
    (by gates) fun _ _ => rfl
  have select : HasCirc (fun x : ((G → Word d) × Word w) × Word b => recode (Word b → E) (x.1.1 0) x.2)
      (2 ^ b * (b + 2 * len E)) := by gates
  refine ((given.subst select).sum_common.congr fun x => ?_).mono (by lengths; omega)
  simp only [A, prod_act, arrays_act, common_act, zero_add]

/-- An array count with one site for each word of the input is the partition function of an invariant sum. -/
theorem isInvariantSum_of_count {K : ℕ} (φ : G ≃+ Word K) {count : (G → Word d) × Word w → ℝ}
    (h : IsArrayCount ((arrays _ _).prod (common _ _)) count s) :
    IsInvariantSum (arrays (Word K) (Word d)) w K ((s + 2) * 2 ^ K)
      fun x => ∑ τ, count (fun a => x (φ a), τ) / 2 ^ num τ := by
  have sites : Fintype.card G = 1 * Fintype.card (Word K) := by rw [Nat.one_mul, Fintype.card_congr φ.toEquiv]
  have renamed := (h.restrict (β := φ.symm.toAddMonoidHom) φ.symm.injective sites).comp
    (B := ((arrays (Word K) (Word d)).restrict (AddMonoidHom.id _)).prod (common _ (Word w)))
    (g := fun x => (fun a => x.1 (φ a), x.2)) (t := 0) (by gates) fun a x => by simp
  exact ⟨AddMonoidHom.id _, _, _, fun _ _ h => h, Nat.mul_le_mul_right _ (by omega), renamed, fun _ => rfl⟩

/-- The conditions under which the input can describe `2 ^ b` sums. The other letters are explained at the top of
`Universal/Descriptions.lean`. -/
structure HasRoomFor (b k r m d w chunk : ℕ) : Prop extends HasRoom k r m d w chunk where
  /-- A word of the input holds an entry for each sum. -/
  entries : 2 ^ b * (k + chunk + 2 * (r + k)) ≤ d
  /-- An index is no longer than the name of a simulated site. -/
  index : b ≤ k
  /-- A site can afford to compare its index with those of all other sites. -/
  sites : 2 ^ r * 2 ^ k * (2 * b + 1) ≤ 2 ^ m

/-- **Step 5.** One invariant sum adds up any `2 ^ b` others, on the input that consists of their entries. -/
theorem exists_universal (room : HasRoomFor b k r m d w chunk) : ∃ V : (Word (k + r) → Word d) → ℝ,
    IsInvariantSum (arrays _ _) w (k + r) ((3 * k + 21) * (2 ^ k * chunk) * 2 ^ (k + r)) V ∧
    ∀ S : Word b → (Word (k + r) → Word d) → ℝ, (∀ i, IsInvariantSum (arrays _ _) w k (2 ^ (r + m) * 2 ^ k) (S i)) →
      ∃ x, V x = ∑ i, S i x := by
  obtain ⟨count, isCount, interprets⟩ := exists_interpreter room.toHasRoom
  have isSum := isInvariantSum_of_count (joinSites k r) (isArrayCount_sum_index isCount b)
  refine ⟨_, isSum.mono (Nat.mul_le_mul_right _ ?size), fun S small => ?value⟩
  case size =>
    have entry := Nat.le_mul_of_pos_left (k + chunk + 2 * (r + k)) (Nat.two_pow_pos b)
    have indices := Nat.mul_le_mul_left (2 ^ b) (room.index.trans (by omega : k ≤ k + chunk + 2 * (r + k)))
    lengths
    linarith [room.input, room.description, room.entries, room.index, room.sites, Nat.zero_le (2 ^ m * depth k r m)]
  case value =>
    choose entry value using fun i => interprets _ (small i)
    refine ⟨fun g => recode _ fun i => entry i ((joinSites k r).symm g), ?_⟩
    simp only [value, Finset.sum_div, AddEquiv.symm_apply_apply,
      recode_recode (α := Word b → Entry k r chunk) (β := Word d) (by lengths; exact room.entries)]
    exact sum_comm

/-! ## The choice of parameters -/

/-- There is room for `2 ^ n` sums with `2 ^ (3n)` sites and shares of `2 ^ (20n)` gates. A description has at most
`2000n` bits for each gate, so a chunk has `2000n * 2 ^ (17n)` bits, and `2 ^ n` entries fit into `2 ^ (19n)` bits. -/
theorem hasRoomFor (positive : 0 < n) (large : 4000 * n ≤ 2 ^ n) (hr : r ≤ n) :
    HasRoomFor (b := n) (k := 3 * n) r (m := 20 * n) (d := 2 ^ (19 * n)) (w := 30 * n)
      (chunk := 2000 * n * 2 ^ (17 * n)) where
  input := by
    have scale : 2 ^ n ≤ 2 ^ (19 * n) := two_pow_le
    have word : 2 ^ (19 * n + 1) ≤ 2 ^ (20 * n) := two_pow_le
    omega
  description :=
    calc _ ≤ 2 ^ (20 * n) * (2000 * n) := Nat.mul_le_mul_left _ (by unfold depth; omega)
      _ = _ := by ring
  entries :=
    calc _ ≤ 2 ^ n * (4000 * n * 2 ^ (17 * n)) :=
          Nat.mul_le_mul_left _ (by linarith [Nat.le_mul_of_pos_right n (Nat.two_pow_pos (17 * n))])
      _ ≤ 2 ^ n * (2 ^ n * 2 ^ (17 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ large)
      _ = _ := by ring
  index := by omega
  sites :=
    calc _ ≤ 2 ^ r * 2 ^ (3 * n) * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by simp only [← pow_add]; exact two_pow_le

/-- The constants 1/2 and 0 are small invariant sums. The partition function tests that the scale is 1 and that `P`
holds. -/
theorem isInvariantSum_half (P : Prop) (w0 : 0 < w) :
    IsInvariantSum (arrays (Word (k + r)) (Word d)) w k ((2 * w + 1) * 2 ^ k) fun _ => 𝟙[P] / 2 :=
  ⟨remaining (joinSites k r), _, _, remaining_injective _, le_rfl,
    .test _ (P := fun p => p.2 = bin w 1 ∧ P) (by gates),
    fun x => by simp [ind_and, mul_div_assoc, num_bin (Nat.one_lt_two_pow w0.ne')]⟩

/-- A list of functions can be filled up with zeros to a family of any larger size. -/
theorem exists_padded_family {X : Type} {Piece : (X → ℝ) → Prop} (zero : Piece 0) {pieces : List (X → ℝ)}
    (kind : ∀ S ∈ pieces, Piece S) (ι : Type) [Fintype ι] (few : pieces.length ≤ Fintype.card ι) :
    ∃ family : ι → X → ℝ, (∀ i, Piece (family i)) ∧ ∑ i, family i = pieces.sum := by
  let padded := pieces ++ List.replicate (Fintype.card ι - pieces.length) 0
  have all : ∀ S ∈ padded, Piece S := List.forall_mem_append.2 ⟨kind, List.forall_mem_replicate.2 (.inr zero)⟩
  have number : ι ≃ Fin padded.length := Fintype.equivFinOfCardEq (by simp [padded, few])
  refine ⟨fun i => padded.get (number i), fun i => all _ (padded.get_mem _), ?_⟩
  rw [number.sum_comp, ← List.sum_ofFn, List.ofFn_get]
  simp [padded]

end Universal

open Universal in
/-- **Proposition 8.4.** The input is an array of `2 ^ (3n + r)` words of `2 ^ (19n)` bits, and a scale has `30n` bits.
Call an invariant sum small if it has `2 ^ (3n)` sites and a total size of at most `2 ^ (23n + r)`. There is a sum `V`,
with `2 ^ r` times as many sites but larger by only the factor `n ^ 3`, such that for every list of fewer than `2 ^ n`
small sums there is an input on which `V` is 1/2 plus their total. -/
theorem universal_sum : ∀ᶠ n : ℕ in atTop, ∀ r ≤ n, ∃ V : (Word (3 * n + r) → Word (2 ^ (19 * n))) → ℝ,
    IsInvariantSum (arrays _ _) (30 * n) (3 * n + r) (n ^ 3 * 2 ^ (23 * n + r)) V ∧
    ∀ pieces : List _, pieces.length < 2 ^ n →
      (∀ S ∈ pieces, IsInvariantSum (arrays _ _) (30 * n) (3 * n) (2 ^ (23 * n + r)) S) →
      ∃ x, V x = 1 / 2 + pieces.sum x := by
  filter_upwards [eventually_ge_atTop 20000, (by growth : ∀ᶠ n : ℕ in atTop, 4000 * n ≤ 2 ^ n)] with n large linear r hr
  obtain ⟨V, isSum, universal⟩ := exists_universal (hasRoomFor (by omega) linear hr)
  rw [← pow_add, show r + 20 * n + 3 * n = 23 * n + r by omega] at universal
  refine ⟨V, isSum.mono ?_, fun pieces few small => ?_⟩
  · have factor : (3 * (3 * n) + 21) * 2000 ≤ n * n := le_trans (by omega) (Nat.mul_le_mul_right n large)
    calc _ = (3 * (3 * n) + 21) * 2000 * (n * 2 ^ (23 * n + r)) := by ring
      _ ≤ n * n * (n * 2 ^ (23 * n + r)) := Nat.mul_le_mul_right _ factor
      _ = _ := by ring
  -- Add the constant 1/2 to the list, and fill it up with zeros.
  let Small := IsInvariantSum (arrays (Word (3 * n + r)) (Word (2 ^ (19 * n)))) (30 * n) (3 * n) (2 ^ (23 * n + r))
  have constant (P : Prop) : Small fun _ => 𝟙[P] / 2 := (isInvariantSum_half P (by omega)).mono <|
    calc _ ≤ 2 ^ n * 2 ^ (3 * n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_add]; exact two_pow_le
  have half : Small fun _ => 1 / 2 := by simpa only [ind_true] using constant True
  have zero : Small fun _ => 0 := by simpa only [ind_false, zero_div] using constant False
  obtain ⟨family, allSmall, total⟩ :=
    exists_padded_family zero (List.forall_mem_cons.2 ⟨half, small⟩) (Word n) (by rwa [card_word])
  obtain ⟨x, value⟩ := universal family allSmall
  exact ⟨x, by rw [value, ← Finset.sum_apply, total, List.sum_cons, Pi.add_apply]⟩

end Superlinear
