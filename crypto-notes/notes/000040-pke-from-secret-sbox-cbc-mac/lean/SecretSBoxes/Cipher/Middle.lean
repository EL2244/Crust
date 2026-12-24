import SecretSBoxes.Basic
import SecretSBoxes.Statements

/-!
# Looking through one S-box

The inputs of the middle layer are computed from the plaintext by S-boxes and then a linear map, one diagonal at a time.
Its outputs are computed from the ciphertext in the same way, one column at a time. So each middle S-box ties a sum of
lookups at a diagonal to a sum of lookups at a column. Nothing else ties the two: they are uniform subject to this one
equation, because the other words of the column come from other diagonals.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Function

variable {K w : ℕ}

/-! ## S-boxes followed by a linear map -/

/-- The entry of a linear map in row `i` and column `j`. -/
def entry (L : Column K w ≃+ Column K w) (i j : Fin K) : Word w →+ Word w :=
  .mk' (fun v => L (Pi.single j v) i) fun u v => by rw [Pi.single_add, map_add, Pi.add_apply]

theorem apply_eq_sum_entries (L : Column K w ≃+ Column K w) (a : Column K w) (i : Fin K) :
    L a i = ∑ j, entry L i j (a j) := by
  conv_lhs => rw [← Finset.univ_sum_single a, map_sum, Finset.sum_apply]
  rfl

/-- Apply an S-box to each word of a column, and then a linear map. -/
def layer (L : Column K w ≃+ Column K w) (S : Fin K → SBox w) : Column K w ≃ Column K w :=
  (Equiv.piCongrRight S).trans L.toEquiv

theorem layer_apply (L : Column K w ≃+ Column K w) (S : Fin K → SBox w) (a : Column K w) :
    layer L S a = L fun j => S j (a j) := rfl

/-- What input word `j` adds to output word `i`. -/
def EntriesInvertible.summand {L : Column K w ≃+ Column K w} (h : EntriesInvertible L) (S : Fin K → SBox w)
    (i j : Fin K) : SBox w :=
  (S j).trans (.ofBijective (entry L i j) (h i j))

/-- Each output word is a sum of lookups in permutations. -/
theorem EntriesInvertible.layer_eq_sum {L : Column K w ≃+ Column K w} (h : EntriesInvertible L) (S : Fin K → SBox w)
    (a : Column K w) (i : Fin K) : layer L S a i = ∑ j, h.summand S i j (a j) :=
  apply_eq_sum_entries L _ i

/-! ## The middle layer, seen from both sides

Diagonal number `k` of a block `x` is `shiftRows x k`. -/

variable (Λ : Mixing K w) (S : Key K w)

/-- From diagonal `k` of the plaintext to the inputs of the S-boxes `S 1 k i`. -/
def middleInputs (k : Fin K) : Column K w ≃ Column K w := layer (Λ 0 k) fun j => S 0 (k + j) j

/-- From column `k` of the ciphertext back to the outputs of the S-boxes `S 1 (k + i) i`. -/
def middleOutputs (k : Fin K) : Column K w ≃ Column K w := layer (Λ 1 k).symm fun j => (S 2 k j).symm

theorem middle_link (x : Block K w) (k i : Fin K) :
    S 1 (k + i) i (middleInputs Λ S (k + i) (shiftRows x (k + i)) i) = middleOutputs Λ S k (encrypt Λ S x k) i := by
  have undo (m : Column K w) : middleOutputs Λ S k (fun j => S 2 k j (Λ 1 k m j)) = m := by
    simp only [middleOutputs, layer_apply, Equiv.symm_apply_apply]
    exact (Λ 1 k).symm_apply_apply m
  exact (congrFun (undo fun i => S 1 (k + i) i (middleInputs Λ S (k + i) (shiftRows x (k + i)) i)) i).symm

/-- The `K` links of a column determine it. -/
theorem column_eq_iff (x : Block K w) (k : Fin K) (b : Column K w) : encrypt Λ S x k = b ↔
    ∀ i, S 1 (k + i) i (middleInputs Λ S (k + i) (shiftRows x (k + i)) i) = middleOutputs Λ S k b i := by
  simp only [middle_link, ← funext_iff, Equiv.apply_eq_iff_eq]

/-- **Equation (4.1).** -/
theorem _root_.SecretSBoxes.middle_sbox_links_two_sums : MiddleSBoxLinksTwoSums := fun _ _ Λ S k i admissible =>
  ⟨_, _, fun x => (congrArg _ ((admissible 0 (k + i)).1.layer_eq_sum _ (shiftRows x (k + i)) i).symm).trans
    ((middle_link Λ S x k i).trans ((admissible 1 k).2.layer_eq_sum _ _ i))⟩

/-! ## A diagonal and a column are uniform subject to their link -/

theorem shiftRows_injective : Injective (shiftRows (K := K) (w := w)) := fun _ _ same => funext₂ fun k i => by
  have : NeZero K := ⟨k.pos.ne'⟩
  simpa [shiftRows] using congrFun₂ same (k - i) i

theorem card_column (K w : ℕ) : Fintype.card (Column K w) = N w ^ K := by
  rw [Fintype.card_fun, card_word, Fintype.card_fin]

/-- The inputs of the middle layer are uniform. Here its columns are numbered from `k` on. -/
theorem middleInputs_uniform (k : Fin K) :
    (law fun (x : Block K w) l => middleInputs Λ S (k + l) (shiftRows x (k + l))) = unif (Block K w) :=
  law_bijective <| Finite.injective_iff_bijective.1 fun x x' same => shiftRows_injective <| funext fun l => by
    have : NeZero K := ⟨k.pos.ne'⟩
    simpa using congrFun same (l - k)

theorem pr_word_eq (i : Fin K) (v : Word w) : ((unif (Column K w)).pr fun a => a i = v) = 1 / N w := by
  rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Word w)) i (· = v), pr_unif_eq, card_word]

/-- Each of the `N ^ (2 K - 1)` pairs of a diagonal and a column that satisfy their link is equally likely. -/
theorem pr_diagonal_and_column (k i : Fin K) {a b : Column K w}
    (link : S 1 (k + i) i (middleInputs Λ S (k + i) a i) = middleOutputs Λ S k b i) :
    ((unif (Block K w)).pr fun x => shiftRows x (k + i) = a ∧ encrypt Λ S x k = b) = N w / N w ^ K / N w ^ K := by
  -- The event fixes one whole column of the middle inputs, and one word in each of the others.
  let fixed (l : Fin K) (u : Column K w) : Prop :=
    if l = i then u = middleInputs Λ S (k + i) a else u l = (S 1 (k + l) l).symm (middleOutputs Λ S k b l)
  have event (x : Block K w) : shiftRows x (k + i) = a ∧ encrypt Λ S x k = b ↔
      ∀ l, fixed l (middleInputs Λ S (k + l) (shiftRows x (k + l))) := by
    simp only [column_eq_iff, fixed, Equiv.eq_symm_apply]
    have := (middleInputs Λ S (k + i)).injective (a₁ := shiftRows x (k + i)) (a₂ := a)
    constructor
    · grind
    · intro all
      have := all i
      grind
  have each (l : Fin K) : (unif (Column K w)).pr (fixed l) = (if l = i then (N w : ℝ) / N w ^ K else 1) / N w := by
    by_cases own : l = i <;> simp only [fixed, own, ite_true, ite_false]
    · have := one_pos.trans_le (one_le_N w)
      rw [pr_unif_eq, card_column, Nat.cast_pow (N w)]
      field_simp
    · exact pr_word_eq _ _
  rw [Law.pr_congr _ event, pr_unif_comp (middleInputs_uniform Λ S k) fun u => ∀ l, fixed l (u l),
    unif_fun (Fin K) (Column K w), Law.pr_pi_forall _ fixed]
  simp only [each, Finset.prod_div_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end SecretSBoxes.Cipher
