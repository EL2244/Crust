import OneKey.Words
import OneKey.Counting.ChainSystem

/-!
# The chains of a word in a given world

Once the permutations are fixed, a key and an input at position 0 determine an entry at every position of a word. These are
the chains in the wide sense, whose entries need not be known to the distinguisher. They form a `ChainSystem`.
-/

namespace OneKey.Word
open Equiv Finset

variable {ι K X : Type} (w : Word ι K X) (ω : World ι X)

/-- The map from the input at position 0 to the input at position `t`, under the key `k`. -/
def carry (k : K) : ℕ → Perm X
  | 0 => 1
  | t + 1 => w.link t k * ω.perm (w.letter t) * carry k t

/-- The entry at position `t` of the chain with key `k` that starts at `x`. -/
def entry (k : K) (x : X) (t : ℕ) : X × X := (w.carry ω k t x, ω.perm (w.letter t) (w.carry ω k t x))

theorem carry_succ (k : K) (x : X) (t : ℕ) : w.carry ω k (t + 1) x = w.link t k (w.entry ω k x t).2 := rfl

/-- Every entry lies on a chain, for every key. -/
theorem exists_entry_eq (k : K) (t : ℕ) (u : X) : ∃ x, w.entry ω k x t = (u, ω.perm (w.letter t) u) :=
  ⟨(w.carry ω k t).symm u, by simp [entry]⟩

variable {ω}

/-- Suppose that a stretch of a chain of the world `ω` is also present in the world `ω'`. Then a chain of `ω'` with the
same key follows either all of that stretch or none of it. -/
theorem carry_eq_iff {ω' : World ι X} {k : K} {x : X} (x' : X) {s t : ℕ} (le : s ≤ t)
    (present : ∀ i, s ≤ i → i < t → ω'.perm (w.letter i) (w.entry ω k x i).1 = (w.entry ω k x i).2) :
    w.carry ω' k t x' = w.carry ω k t x ↔ w.carry ω' k s x' = w.carry ω k s x := by
  induction t, le using Nat.le_induction with
  | base => rfl
  | succ t le ih =>
    rw [carry_succ, carry_succ, (w.link t k).injective.eq_iff, ← present t le t.lt_succ_self]
    exact (ω'.perm _).injective.eq_iff.trans (ih fun i a b => present i a (by omega))

variable [DecidableEq ι] [DecidableEq X] (ω)

/-- The chains of `w` in the world `ω`, with the entries that are known from the history `h`. -/
def system (h : History ι X) : ChainSystem K (K × X) (X × X) where
  key f := f.1
  entry t f := w.entry ω f.1 f.2 t
  known t := table h (w.letter t)
  forward t := forward h (w.letter t)
  eq_of_key_of_entry := by
    rintro t ⟨k, x⟩ ⟨_, y⟩ ⟨⟩ eq
    exact congrArg _ ((w.carry ω k t).injective (congrArg Prod.fst eq))

variable [Fintype K] [DecidableEq K] [Fintype X] {ω} {h : History ι X}

/-- A set is no larger than a number of chains if each of its members can be read off one of them. -/
theorem card_le_count {β : Type} {T : Finset β} {I : Finset ℕ} {U : ℕ → Finset (X × X)} {k : K} (read : X → β)
    (onto : ∀ b ∈ T, ∃ x, read x = b ∧ ∀ i ∈ I, w.entry ω k x i ∈ U i) : #T ≤ (w.system ω h).count I U k :=
  card_le_card_of_surjOn (fun f : K × X => read f.2) fun b hb =>
    (onto b hb).elim fun x hx => ⟨(k, x), mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, hx.2⟩), hx.1⟩

/-- The chains that the distinguisher can see are among those of the system. -/
theorem chains_le_count (c : Consistent ω h) (k : K) (i j : ℕ) :
    w.chains h k i j ≤ (w.system ω h).count (Ico i j) (w.system ω h).known k := by
  refine w.card_le_count (w.carry ω k i) fun u hu => ?_
  obtain ⟨p, path, rfl⟩ := mem_starts.1 hu
  obtain ⟨x, start⟩ := (w.carry ω k i).surjective (p i)
  have step (t : ℕ) (le : i ≤ t) (lt : t < j) (eq : w.carry ω k t x = p t) :
      w.entry ω k x t = (p t, (w.link t k).symm (p (t + 1))) := by
    rw [entry, eq, c.contains _ _ (mem_linked.1 (path t le lt))]
  have follows (t : ℕ) (le : i ≤ t) : t < j → w.carry ω k t x = p t := by
    induction t, le using Nat.le_induction with
    | base => exact fun _ => start
    | succ t le ih => exact fun lt => by rw [carry_succ, step t le (by omega) (ih (by omega)), apply_symm_apply]
  refine ⟨x, start, fun t ht => ?_⟩
  obtain ⟨le, lt⟩ := mem_Ico.1 ht
  rw [step t le lt (follows t le lt)]
  exact mem_linked.1 (path t le lt)

end OneKey.Word
