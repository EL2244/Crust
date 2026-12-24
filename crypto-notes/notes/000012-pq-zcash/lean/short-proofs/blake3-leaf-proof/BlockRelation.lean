import NovelBasisSoundness
import CircuitGadgets.DerivedWords
/-! The prototype's block matrices as the bit matrices of the modelled relation. -/
open Finset Classical LeafProofGame
namespace Block
variable {F : Type} [Field F] [CharP F 2] {k : ℕ}

/-- The columns of row (bit i, word j) of an exported matrix: the base-65536 digits of its numeral, less one. -/
def cols (M : List (List ℕ)) (j i : ℕ) : List ℕ := (Nat.digits 65536 ((M.getD j []).getD i 0)).map (· - 1)

theorem dec_digits : ∀ f n, n < 65536 ^ f → Bits.dec f n = (Nat.digits 65536 n).map (· - 1)
  | 0, n, h => by obtain rfl : n = 0 := by omega
                  rfl
  | f + 1, n, h => by
      rw [Bits.dec]; split_ifs with z
      · simp [z]
      · rw [Nat.digits_def' (by norm_num) (by omega), List.map_cons,
          dec_digits f _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h))]

theorem rows_fit : ∀ M ∈ [Dump.A, Dump.B, Dump.C], ∀ l ∈ M, ∀ n ∈ l, n < 65536 ^ 128 := by decide +kernel

/-- The bound on the length of a row in Bits.row cuts no row of the three matrices. -/
theorem row_cols (M) (hM : M ∈ [Dump.A, Dump.B, Dump.C]) (j i) : Bits.row M j i = cols M j i := by
  refine dec_digits _ _ ?_
  rw [List.getD_eq_getElem?_getD (l := M)]
  cases e : M[j]? with
  | none => simp
  | some l =>
    rw [Option.getD_some, List.getD_eq_getElem?_getD]
    cases e' : l[i]? with
    | none => simp
    | some n => exact rows_fit M hM l (List.mem_of_getElem? e) n (List.mem_of_getElem? e')

/-- An exported matrix over F: row (bit i, word w1 + 64 w2), column y = word + 256 bit, with k = 14. -/
def mat (M : List (List ℕ)) (i : Fin 64) (w1 : Cube 6) (w2 : Cube 2) (y : Cube k) : F :=
  ((cols M (valC 6 w1 (valC 2 w2 0)) i).count (valC k y 0) : ℕ)

theorem mat_bit (M i w1 w2) (y : Cube k) : IsBit (mat (F := F) M i w1 w2 y) := CharTwo.natCast_cases F _

def ind (b : Bool) : F := if b then 1 else 0

theorem valC_inj : ∀ k (c d : Cube k) {a b}, valC k c a = valC k d b → c = d ∧ a = b
  | 0, _, _, _, _, h => ⟨rfl, h⟩
  | k + 1, (x, c), (y, d), a, b, h => by
      simp only [valC] at h
      have : x = y := by cases x <;> cases y <;> simp at h ⊢ <;> omega
      subst this
      obtain ⟨rfl, rfl⟩ := valC_inj k c d (a := a) (b := b) (by omega)
      exact ⟨rfl, rfl⟩

theorem sum_count (hk : k = 14) (z : ℕ → BitVec 64) : ∀ l : List ℕ,
    ∑ y : Cube k, ((l.count (valC k y 0) : ℕ) : F) * ind (Bits.col z (valC k y 0)) = ind (Bits.ev z l)
  | [] => by simp [Bits.ev, ind]
  | c :: l => by
      have one : ∑ y : Cube k, (if c = valC k y 0 then (1 : F) else 0) * ind (Bits.col z (valC k y 0))
          = ind (Bits.col z c) := by
        by_cases h : c < 2 ^ k
        · obtain ⟨y, (rfl : valC k y 0 = c)⟩ := pos_surj k [] c (by simpa using h)
          rw [sum_eq_single y (fun b _ hb => by rw [if_neg fun e => hb (valC_inj _ _ _ e).1.symm, zero_mul]) (by simp),
            if_pos rfl, one_mul]
        · rw [Bits.col, BitVec.getLsbD_of_ge _ _ (by subst hk; omega)]
          exact sum_eq_zero fun y _ => by
            rw [if_neg fun e => h (by have := (valC_lt 1 0 k y).2 one_pos; omega), zero_mul]
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
        sum_add_distrib, one, sum_count hk z l, Bits.ev]
      cases Bits.col z c <;> cases Bits.ev z l <;> simp [ind, CharTwo.add_self_eq_zero]

/-- With the exported matrices, the bit constraints of the modelled relation hold for a block exactly when its
words satisfy Block.Sat. -/
theorem bits_iff_sat (hk : k = 14) (z : ℕ → BitVec 64) (t : Cube k → F) (h : ∀ y, t y = ind (Bits.col z (valC k y 0))) :
    (∀ i w1 w2, (∑ y, mat Dump.A i w1 w2 y * t y) * (∑ y, mat Dump.B i w1 w2 y * t y) = ∑ y, mat Dump.C i w1 w2 y * t y)
      ↔ Sat z := by
  have b : ∀ a b c : Bool, ind (F := F) a * ind b = ind c ↔ (a && b) = c := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [ind]
  have e : ∀ M i w1 w2, ∑ y, mat M i w1 w2 y * t y = ind (Bits.ev z (cols M (valC 6 w1 (valC 2 w2 0)) i)) :=
    fun M i w1 w2 => (sum_congr rfl fun y _ => by rw [h, mat]).trans (sum_count hk z _)
  simp only [e, b, Sat, Bits.SatM, row_cols _ (.head _), row_cols _ (.tail _ (.head _)),
    row_cols _ (.tail _ (.tail _ (.head _)))]
  refine ⟨fun H j hj i hi => ?_, fun H i w1 w2 => H _ ?_ _ i.2⟩
  · obtain ⟨y, (rfl : valC 6 y.1 (valC 2 y.2 0) = j)⟩ := pos_surj 2 [6] j (by simpa using hj)
    exact H ⟨i, hi⟩ _ _
  · exact (valC_lt 4 _ 6 w1).2 ((valC_lt 1 0 2 w2).2 one_pos)

/-- The words of a block with bits t. -/
noncomputable def words (t : Cube k → F) (j : ℕ) : BitVec 64 :=
  .ofNat 64 (Nat.ofBits (n := 64) fun i => decide (∃ y, valC k y 0 = j + 256 * i ∧ t y = 1))

theorem words_spec (hk : k = 14) (t : Cube k → F) (ht : ∀ y, IsBit (t y)) (y) : t y = ind (Bits.col (words t) (valC k y 0)) := by
  have lt : valC k y 0 < 2 ^ 14 := by simpa [hk] using (valC_lt 1 0 k y).2 one_pos
  have : Bits.col (words t) (valC k y 0) = decide (t y = 1) := by
    rw [Bits.col, words, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ (by omega), decide_eq_true (by omega),
      Bool.true_and, decide_eq_decide, Nat.mod_add_div]
    exact ⟨fun ⟨_, e, h⟩ => (valC_inj _ _ _ e).1 ▸ h, fun h => ⟨y, rfl, h⟩⟩
  rw [this]
  rcases ht y with e | e <;> simp [ind, e]

#print axioms row_cols
#print axioms bits_iff_sat
end Block
