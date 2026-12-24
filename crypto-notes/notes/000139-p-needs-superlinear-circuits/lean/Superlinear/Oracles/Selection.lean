import Superlinear.Oracles.Computes
import Superlinear.Oracles.SelectedEdges

/-! # Gathering a few items (Lemma 17.4, Steps 2 and 3)

A few items of a long list are flagged, and we want them in a short list of *slots*. A signed sum need not work out
which item goes where. It guesses a way of sending the flagged items to distinct slots, and weights the guesses with
signs that add up to 1.

Lemma 9.2 does this for half as many slots as items. By repeating it we make the list of slots as short as we like, at a
constant number of gates for each bit. Sparse send-receive needs that, and a compaction step uses a single halving. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι R R' : Type} [Fintype ι] [Fintype R] [Fintype R'] {t size size' n : ℕ}

/-- A way of guessing distinct slots `R` for the flagged items among `ι`, if at most `t` items are flagged. Its guesses,
its signs, and moving one bit of every item each cost about `size`. -/
structure Selection (ι R : Type) [Fintype ι] [Fintype R] (t size : ℕ) : Type 1 where
  /-- The guessed bits. -/
  Guess : Type
  [strings : Strings Guess]
  [guesses : Fintype Guess]
  /-- The weight of a guess for given flags. A guess is *valid* if its weight is not 0. -/
  sign : (ι → Bool) × Guess → ℝ
  /-- The slot of an item. -/
  slot : Guess → ι → R
  /-- The item in a slot, if there is one. -/
  source : Guess → R → Option ι
  abs_sign : ∀ p, |sign p| ≤ 1
  /-- With at most `t` flags, the signs add up to 1. -/
  sum_sign : ∀ A : ι → Bool, (univ.filter fun i => A i).card ≤ t → ∑ g, sign (A, g) = 1
  /-- Under a valid guess, the slots hold exactly the flagged items. -/
  source_iff : ∀ A g, sign (A, g) ≠ 0 → ∀ r i, source g r = some i ↔ A i ∧ slot g i = r
  short : len Guess ≤ size
  sign_cheap : IsSignedSum sign size
  /-- Gates move the items to their slots, and fill the other slots with `idle`. -/
  gather : ∀ {α : Type} [Strings α] (idle : α),
    HasCirc (fun (p : Guess × (ι → α)) r => (source p.1 r).elim idle p.2) (size * (len α + 1))
  /-- Gates bring the contents of the slots back to the items. -/
  scatter : ∀ (α : Type) [Strings α], HasCirc (fun (p : Guess × (R → α)) i => p.2 (slot p.1 i)) (size * (len α + 1))

attribute [instance] Selection.strings Selection.guesses

namespace Selection

/-- The slots hold each flagged item once. -/
theorem sum_source (S : Selection ι R t size) {A : ι → Bool} {g : S.Guess} (h : S.sign (A, g) ≠ 0) (f : ι → ℕ) :
    ∑ r, (S.source g r).elim 0 f = ∑ i, if A i then f i else 0 := by
  classical
  have entry (r : R) : (S.source g r).elim 0 f = ∑ i, if S.source g r = some i then f i else 0 := by
    cases S.source g r <;> simp
  simp only [entry, S.source_iff A g h, ite_and]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- One selection after another. For the second, a slot is flagged if it has received a flagged item. -/
def trans (S : Selection ι R t size) (S' : Selection R R' t size') : Selection ι R' t (3 * size + size' + 2) where
  Guess := S.Guess × S'.Guess
  sign p := S.sign (p.1, p.2.1) * S'.sign (fun r => (S.source p.2.1 r).elim false p.1, p.2.2)
  slot g i := S'.slot g.2 (S.slot g.1 i)
  source g r := (S'.source g.2 r).bind (S.source g.1)
  abs_sign p := (abs_mul _ _).trans_le (mul_le_one₀ (S.abs_sign _) (abs_nonneg _) (S'.abs_sign _))
  sum_sign A few := by
    rw [Fintype.sum_prod_type, ← S.sum_sign A few]
    refine sum_congr rfl fun g _ => ?_
    by_cases zero : S.sign (A, g) = 0
    · simp [zero]
    simp only [← mul_sum]
    rw [S'.sum_sign, mul_one]
    rw [card_filter] at few ⊢
    refine (sum_le_sum fun r _ => ?_).trans ((S.sum_source zero fun _ => 1).trans_le few)
    cases S.source g r <;> simp only [Option.elim] <;> split_ifs <;> simp_all
  source_iff A g h r i := by
    have first := S.source_iff A g.1 (left_ne_zero_of_mul h)
    have second := S'.source_iff _ g.2 (right_ne_zero_of_mul h)
    simp only [Option.bind_eq_some_iff, first, second]
    refine ⟨fun ⟨_, ⟨_, same⟩, flagged, eq⟩ => ⟨flagged, eq ▸ same⟩,
      fun ⟨flagged, same⟩ => ⟨_, ⟨?_, same⟩, flagged, rfl⟩⟩
    rwa [(first _ i).2 ⟨flagged, rfl⟩]
  short := by have := S.short; have := S'.short; lengths; omega
  sign_cheap := by
    have first : HasCirc (fun p : (ι → Bool) × S.Guess × S'.Guess => (p.1, p.2.1)) 0 := by gates
    have second : HasCirc (fun p : (ι → Bool) × S.Guess × S'.Guess =>
      (fun r => (S.source p.2.1 r).elim false p.1, p.2.2)) (2 * size) := by gates [S.gather false]
    exact ((S.sign_cheap.comp first).mul (S'.sign_cheap.comp second)).mono (by omega)
  gather {α} _ idle := by
    have first : HasCirc (fun p : (S.Guess × S'.Guess) × (ι → α) => (p.1.2, fun r => (S.source p.1.1 r).elim idle p.2))
      (size * (len α + 1)) := by gates [S.gather idle]
    refine (((S'.gather idle).comp first).mono (by nlinarith)).congr fun p => funext fun r => ?_
    dsimp only
    cases S'.source p.1.2 r <;> rfl
  scatter α _ := by
    have first : HasCirc (fun p : (S.Guess × S'.Guess) × (R' → α) => (p.1.1, fun r => p.2 (S'.slot p.1.2 r)))
      (size' * (len α + 1)) :=
      ((Circ.fst (Circ.fst Circ.id)).prodMk ((S'.scatter α).comp
        ((Circ.snd (Circ.fst Circ.id)).prodMk (Circ.snd Circ.id)))).mono (by omega)
    exact ((S.scatter α).comp first).mono (by nlinarith)

open SelectedEdges in
/-- The graph of Lemma 9.2 halves the list. -/
theorem exists_halving (items : Fintype.card ι ≤ 2 * n) (large : 4 ≤ n) (few : sparsity * t ≤ n) :
    Nonempty (Selection ι (Fin n) t (2 ^ 18 * n)) := by
  obtain ⟨edge, degree, concentrates⟩ := exists_plain_concentrator ι items large
  exact ⟨{
    Guess := ι → Word 8
    guesses := Fintype.ofFinite _
    sign p := selectionSign edge (fun i => p.1 i) p.2
    slot := slotOf edge
    source := sourceOf edge
    abs_sign p := abs_selectionSign_le _ _ _
    sum_sign A sparse := concentrates.sum_sign _ ((Nat.mul_le_mul_left _ sparse).trans few)
    source_iff A p valid r i := by
      obtain ⟨matched, flags⟩ := of_selectionSign_ne_zero valid
      exact (sourceOf_eq_some matched r i).trans (and_congr_left' (flags i).symm)
    short := by lengths; omega
    sign_cheap := isSignedSum_sign items degree (by omega)
    gather idle := hasCirc_gather degree idle
    scatter α _ := hasCirc_scatter items α }⟩

/-- Halving `k + 1` times leaves `n` slots. The costs form a geometric series, so their total is linear in the number of
items. -/
theorem exists_gathering (large : 4 ≤ n) (few : sparsity * t ≤ n) (k : ℕ) : ∀ (ι : Type) [Fintype ι],
    Fintype.card ι ≤ 2 * (2 ^ k * n) → ∃ size ≤ 2 ^ 21 * (2 ^ k * n), Nonempty (Selection ι (Fin n) t size) := by
  induction k with
  | zero => exact fun ι _ items => ⟨_, by omega, exists_halving (by omega) large few⟩
  | succ k ih =>
    intro ι _ items
    have longer : n ≤ 2 ^ k * n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    rw [Nat.pow_succ', Nat.mul_assoc] at items
    obtain ⟨first⟩ := exists_halving (t := t) items (by omega) (by omega)
    obtain ⟨size, small, ⟨rest⟩⟩ := ih (Fin (2 * (2 ^ k * n))) (by simp)
    exact ⟨_, by rw [Nat.pow_succ' (n := k), Nat.mul_assoc]; omega, ⟨first.trans rest⟩⟩

variable {O : Oracle} {α β : Type} [Strings α] [Strings β] {N c : ℕ}

/-- A program may use a selection as if it had been computed. If `g` has the same result `f x` under all valid guesses,
then the signs disappear, and only the guessed bits have to be paid for. -/
theorem computes (S : Selection ι R t size) {g : α × S.Guess → β} {f : α → β} {P : α → Prop}
    (h : ComputesOn O N (fun p => P p.1) g c)
    (flags : α → ι → Bool) (few : ∀ x, P x → (univ.filter fun i => flags x i).card ≤ t)
    (right : ∀ x guess, S.sign (flags x, guess) ≠ 0 → g (x, guess) = f x) (circuit : HasCirc flags 0 := by gates) :
    ComputesOn O N P f (c + (O.guessPrice + 2) * size + 2) := by
  obtain ⟨F, runs, value⟩ := h
  have wiring : HasCirc (fun p : α × S.Guess => (flags p.1, p.2)) 0 := by gates
  refine ⟨_, (runs.guess (S.sign_cheap.comp wiring) fun _ => S.abs_sign _).le ?_, fun x hx y => ?_⟩
  · linarith [S.short, Nat.mul_le_mul_left O.guessPrice S.short]
  · rw [← one_mul 𝟙[y = f x], ← S.sum_sign _ (few x hx), sum_mul]
    refine sum_congr rfl fun guess _ => ?_
    by_cases zero : S.sign (flags x, guess) = 0
    · simp [zero]
    · rw [value (x, guess) hx, right x guess zero]

end Selection

end Superlinear.Recursion
