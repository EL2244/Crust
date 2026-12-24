import ArbitraryGates.Moves.Hops.Delivery

/-! # Long words along the edges of an expander (Lemma 10.7)

The middle move of a level must take long words far across their arrays, with only a constant number of sorts within
groups. It can do so because its steps are special. An array is divided into *cells*, each small enough to be sorted,
and the cells are the vertices of an expander that is built into the wiring. A step follows an edge of the expander and
ends at any position of the next cell.

Too many words may want the same edge, so each edge is replaced by many paths of seven hops.

| File | Contents |
|:-|:-|
| `SmallBias` | the expander |
| `Hops/Loads` | few paths are jammed |
| `Hops/Items`, `Hops/Deal` | counting words, and dealing them paths and seats |
| `Hops/Links` | one hop, and many |
| `Hops/Travel` | nearly all words reach the right cell |
| `Hops/Delivery` | they reach their positions, and the other words follow |

Here we choose the sizes and put the parts together. A cell has an eighth of the places of a group, where the paper
takes a half. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear Hops
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G L b h w u y : ℕ}

namespace Hops
variable {A C Γ Ξ Seed : Type} [Strings A] [Strings C] [Strings Γ] [Strings Ξ] [Strings Seed]

theorem character_recode (same : len A = len C) (x y : A) : character (recode C x) (recode C y) = character x y := by
  let source : Idx C ≃ Idx A := (place C).trans ((finCongr same.symm).trans (place A).symm)
  refine congrArg bitSign (Fintype.sum_equiv source _ _ fun j => ?_)
  simp only [bits, recode, bit_ofBits, dite_eq_left ((place C j).2.trans_eq same.symm)]
  rfl

/-- A seed consists of a direction and a change of the position within the cell. This is the step that it stands for. -/
def expanderStep (A C : Type) [Strings A] [Strings C] (φ : Ξ → Γ) (seed : Seed) : A :=
  recode A (φ (recode (Ξ × C) seed).1, (recode (Ξ × C) seed).2)

variable [AddCommGroup A] [AddCommGroup C] [LinearBits A] [LinearBits C]

theorem recode_add (x y : A) : recode C (x + y) = recode C x + recode C y :=
  ext_bits fun j => by simp only [recode, LinearBits.bit_add, bit_ofBits]; split_ifs <;> simp

/-- Such a step ends in the cell to which its direction leads. -/
theorem leads_pick [AddCommGroup Γ] [LinearBits Γ] (cells : len A = len (Γ × C)) (φ : Ξ → Γ) (i : A)
    (choice : Bool × Seed × A) :
    Leads C φ (choice.1, (recode (Ξ × C) choice.2.1).1) i (i + pick (expanderStep A C φ) choice) := fun regular => by
  rw [pick, ite_eq_right regular, recode_add, expanderStep, recode_recode cells.ge, Prod.fst_add]

/-- The steps have as small a bias as the edges, since the position within the cell is uniform. -/
theorem IsExpander.smallBias_step [AddCommGroup Γ] [AddCommGroup Ξ] [LinearBits Γ] [LinearBits Ξ] {φ : Ξ → Γ} {δ δ' : ℝ}
    (expander : IsExpander φ δ) (le : δ ≤ δ') (nonneg : 0 ≤ δ') (cells : len A = len (Γ × C))
    (seeds : len Seed = len (Ξ × C)) : SmallBias (expanderStep (Seed := Seed) A C φ) δ' := by
  intro test nonzero
  have parts (x : Γ × C) : character test (recode A x) = character (recode (Γ × C) test) x := by
    rw [← character_recode cells, recode_recode cells.ge]
  replace nonzero : recode (Γ × C) test ≠ 0 := fun zero =>
    nonzero (recode_injective cells.le (by rw [← LinearBits.add_self test, recode_add, zero, add_zero]))
  generalize recode (Γ × C) test = ξ at parts nonzero
  refine (congrArg abs (ex_unif_equiv (recodeEquiv seeds) fun x => character test (recode A (φ x.1, x.2)))).trans_le ?_
  simp only [parts, character_pair ξ, ex_unif_pair, Law.ex_const_mul, Law.ex_mul_const, ex_character]
  by_cases zero : ξ.2 = 0
  · simpa [zero] using (expander.smallBias ξ.1 fun zero' => nonzero (Prod.ext zero' zero)).trans le
  · simpa [zero] using nonneg

end Hops

/-- **Lemma 10.7.** There is a generator of steps, with short seeds and small bias, along which long words can be moved.
Up to `h` words may take any other step. If two words meet, the program rejects. -/
theorem seven_hops {T : Type} [Fintype T] [Nonempty T] (S : Sorter O G b w u)
    (few : SendsFew O T (L * b + 5) w (2 * h) (Fintype.card T * 2 ^ (L * b) * u))
    (batch : G ∣ Fintype.card T * 2 ^ (L * b - b)) (digits : b = 32 * y) (base : 0 < L) (long : 32 * L ≤ y)
    (short : L * b ≤ w) (rare : Fintype.card T * 2 ^ (L * b) ≤ 2 ^ y * h) (ω : Type) [Strings ω] (fits : len ω ≤ w) :
    ∃ k ≤ 2 * b, ∃ step : Word k → Word (L * b), SmallBias step (1 / 2 ^ y) ∧
      MovesAlong O T ω step h (10 ^ 7 * (Fintype.card T * 2 ^ (L * b) * u)) := by
  have ⟨_, _, _, _, _⟩ := S
  have longer : b ≤ L * b := Nat.le_mul_of_pos_left b base
  have enough : L * b = 16 * L * (2 * y) := by rw [digits]; ring
  generalize L * b = B at *
  -- An address has `g` bits for the cell and `c` for the position in it. A direction has `4 * y` bits.
  obtain ⟨g, c, cells, group⟩ : ∃ g c, B = g + c ∧ b = c + 3 := ⟨B - b + 3, b - 3, by omega⟩
  obtain ⟨φ, expander⟩ := exists_expander (n := g) (R := 16 * L) (q := 2 * y) (by omega) (by omega)
  have bias : (2 ^ (16 * L) / 2 ^ (2 * y) : ℝ) ≤ 1 / 2 ^ y := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  -- This is the fraction of the words that may get jammed.
  have jams : 4 * Fintype.card (Word (2 * y) × Word (2 * y)) * (2 ^ (16 * L) / 2 ^ (2 * y) : ℝ) ^ 4 ≤ 1 / 2 ^ y := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), Fintype.card_prod, card_word]
    convert pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 2 + 64 * L + 5 * y ≤ 8 * y by omega) using 1
    all_goals push_cast; ring
  refine ⟨4 * y + c, by omega, expanderStep (Word B) (Word c) φ,
    expander.smallBias_step bias (by positivity) (by lengths; omega) (by lengths; omega), ?_⟩
  let Ξ := Word (2 * y) × Word (2 * y)
  have move := expander.all_words (A := Word B) (T := T) (h := h) S (by rwa [card_word, len_word])
    (batch.trans (Nat.mul_dvd_mul_left _ (by rw [card_word]; exact Nat.pow_dvd_pow 2 (by omega)))) (Word c)
    (by lengths; omega) (by lengths; omega) (by lengths; omega) (by lengths; omega) fits <|
      calc _ ≤ (Fintype.card T : ℝ) * (1 / 2 ^ y * Fintype.card (Word B)) := by gcongr
        _ ≤ h := by
          rw [one_div_mul_eq_div, ← mul_div_assoc, div_le_iff₀' (by positivity), card_word]
          exact mod_cast rare
  -- Each position looks up the edge of its direction in a table, and computes its label. Then the words are moved.
  have edges := (S.table (N := 1) (n := Fintype.card T * 2 ^ (B - b)) (T × Word B) φ
    (by rw [Fintype.card_prod, card_word, mul_assoc, ← pow_add, Nat.sub_add_cancel longer]) (by rwa [one_mul])
    (by lengths; omega) (by lengths; omega)).start (s := 0)
    fun (x : (T × Word B → Bool × Word (4 * y + c) × Word B) × (T × Word B → ω)) i =>
      (recode (Ξ × Word c) (x.1 i).2.1).1
  refine (edges.next move fun ((choice, X), edge) =>
    (fun i => ((choice i).1, (recode (Ξ × Word c) (choice i).2.1).1),
      fun i => i.2 + if (choice i).1 then (choice i).2.2
        else recode (Word B) (edge i, (recode (Ξ × Word c) (choice i).2.1).2), X)).output (fun z => z.2) ?_ ?_
  · rintro ⟨choice, X⟩ Y ⟨_, rfl, moved⟩
    exact moved fun i => leads_pick (by lengths; omega) φ i.2 (choice i)
  · rintro ⟨choice, X⟩ promise
    refine ⟨trivial, ?_⟩
    rintro _ rfl
    exact ⟨fun i => leads_pick (by lengths; omega) φ i.2 (choice i), promise⟩

end ArbitraryGates
