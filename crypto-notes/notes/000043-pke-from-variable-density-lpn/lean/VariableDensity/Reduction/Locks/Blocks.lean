import VariableDensity.Definitions
import VariableDensity.Reduction.Samples

/-!
# The short strings, divided into blocks (Section 4.2)

The short strings have at most `l₀ = a + 1` bits. A block has `g` strings of each length from 2 to `l₀`. The strings of
one bit belong to no block, since their terms are linear.

The paper lets some blocks be smaller than others. Here the reduction fills them up with strings of its own, so that all
blocks have the same set of guesses.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset Function

/-! ## Counting matches -/

section
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, DecidableEq (V i)]

/-- The parity of the number of places where `x` agrees with `k`. -/
def agreement (k x : ∀ i, V i) : F2 := ∑ i, if x i = k i then 1 else 0

theorem agreement_update [DecidableEq ι] (k x : ∀ i, V i) (i : ι) (v : V i) :
    agreement k (update x i v) = agreement k x + ((if x i = k i then 1 else 0) + if v = k i then 1 else 0) := by
  have change : agreement k x + agreement k (update x i v) = (if x i = k i then 1 else 0) + if v = k i then 1 else 0 := by
    rw [agreement, agreement, ← sum_add_distrib,
      Fintype.sum_eq_single i fun j other => by rw [update_of_ne other, CharTwo.add_self_eq_zero], update_self]
  rw [← change, CharTwo.add_cancel_left]

theorem hasCirc_agreement [∀ i, Bits (V i)] [∀ i, Faithful (V i)] {n : ℕ} (short : ∀ i, len (V i) ≤ n) (k : ∀ i, V i) :
    HasCirc (agreement k) (Fintype.card ι * (n + 1)) :=
  (HasCirc.sum univ fun i _ => ((hasCirc_eq_const (k i)).comp_proj (.apply i)).mono (short i)).mono (by simp)

end

/-! ## Blocks and guesses -/

variable {Block : Type} {w g a : ℕ}

/-- The strings of a block. The one at the place `(j, i)` is its `j`-th string of `i + 2` bits. -/
abbrev Place (g a : ℕ) : Type := Fin g × Fin a

/-- A guess for a block lists a string for each place. -/
abbrev Guess (g a : ℕ) : Type := (q : Place g a) → Str (q.2 + 2)

theorem len_le_of_place (q : Place g a) : len (Str (q.2 + 2)) ≤ a + 1 := by
  simp only [len_fun, Fintype.card_fin, len_F2]
  omega

theorem card_guess_le (g a : ℕ) : Fintype.card (Guess g a) ≤ 2 ^ (g * a * (a + 1)) := by
  refine card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos ?_)
  rw [len_pi]
  exact (sum_le_sum fun q _ => len_le_of_place q).trans (by simp)

/-- The short strings of a key or an input: first those of one bit, and then those in the blocks. -/
abbrev Short (Block : Type) (g a : ℕ) : Type := (Block × Fin g → F2) × ((q : Block × Place g a) → Str (q.2.2 + 2))

/-- The strings in the block `B`. Those of the unknown key are the *right guess* for `B`. -/
def blockOf (x : Short Block g a) (B : Block) : Guess g a := fun q => x.2 (B, q)

/-- Sorts the short strings into those of one bit and the others. -/
def arrange (x : Block × Fin g → (i : Fin (a + 1)) → Str (i + 1)) : Short Block g a :=
  (fun j => x j 0 0, fun q => x (q.1, q.2.1) q.2.2.succ)

theorem one_bit_eq_iff {u v : Str 1} : u = v ↔ u 0 = v 0 := by rw [funext_iff, Fin.forall_fin_one]

theorem arrange_bijective : Bijective (arrange : _ → Short Block g a) :=
  ⟨fun _ _ same => funext fun j => funext (Fin.cases (one_bit_eq_iff.2 (congrArg (·.1 j) same))
      fun i => congrArg (·.2 (j.1, j.2, i)) same),
    fun x => ⟨fun j => Fin.cases (fun _ => x.1 j) fun i => x.2 (j.1, j.2, i), rfl⟩⟩

variable [Fintype Block]

/-- The function on the short strings. -/
def shortF (k x : Short Block g a) : F2 := agreement k.1 x.1 + agreement k.2 x.2

theorem shortF_arrange (k x : Block × Fin g → (i : Fin (a + 1)) → Str (i + 1)) :
    shortF (arrange k) (arrange x) = ∑ j, agreement (k j) (x j) := by
  simp only [shortF, agreement, Fin.sum_univ_succ, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => if_congr one_bit_eq_iff.symm rfl rfl
  · simp only [Fintype.sum_prod_type]
    rfl

/-- The function stays pseudorandom when its short strings are put into blocks that have room for them. -/
theorem LooksRandom.in_blocks {χ : Law F2} {S : ℕ} {ε : ℝ} (h : LooksRandom (unif (Strings w (a + 1))) F χ S ε)
    (room : w ≤ Fintype.card Block * g) : LooksRandom (unif (Short Block g a)) shortF χ S ε := by
  obtain ⟨e⟩ : Nonempty (Fin w ↪ Block × Fin g) := Embedding.nonempty_of_card_le (by simpa using room)
  have filled : LooksRandom (unif (Block × Fin g → (i : Fin (a + 1)) → Str (i + 1)))
      (fun k (x : Block × Fin g → (i : Fin (a + 1)) → Str (i + 1)) => ∑ j, agreement (k j) (x j)) χ S ε := by
    rw [← law_extend e.injective, law_prod']
    exact .average (unif _) (fun k own => extend e k own) fun own => .more_terms agreement (fun k => k) h e own
  rw [← law_bijective arrange_bijective]
  refine filled.rewire (f' := fun k => shortF (arrange k)) (.pure ()) (fun _ => arrange) (fun _ => 0)
    (fun _ => by unfold arrange; fun_prop) fun k => ?_
  rw [sample, sample, ← law_bijective arrange_bijective]
  simp only [Law.pure_bind, Law.bind_map, Law.map_map, law_bind, shortF_arrange, add_zero]

end VariableDensity
