import WhiteBox.Background.Indistinguishable
import WhiteBox.Background.Pairs
import WhiteBox.Definitions.PublicKey

/-!
# Tuples and tables of bits as plain strings

The definitions of Section 5 ask for coins, keys and messages that are strings. Ours are tuples and tables, whose bits we
put in a row.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

theorem protocol_error_nonneg {A B M K : Type} (P : Protocol A B M K) : 0 ≤ P.error :=
  Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

/-- A bijection between `X t` and the strings of some length, which takes polynomial time in both directions. -/
structure Spelling (X : ℕ → Type) [∀ t, Coded (X t)] where
  length : ℕ → ℕ
  equiv : ∀ t, X t ≃ Str (length t)
  timeLength : PTime enc length
  timeWrite : PTime (ext enc X) fun x => equiv x.1 x.2
  timeRead : PTime (ext enc fun t => Str (length t)) fun x => (equiv x.1).symm x.2

namespace Spelling

/-- Every type that is made of bits has one. -/
theorem nonempty (X : ℕ → Type) [∀ t, Coded (X t)] [∀ t, Bits (X t)] [∀ t, Coded (Idx (X t))] [∀ t, AddCommGroup (X t)]
    [∀ t, LinearBits (X t)] (h : PSpace enc X := by ptime) : Nonempty (Spelling X) := by
  obtain ⟨φ, hφ, hφ'⟩ := h.idx.exists_equivFin
  have idx := h.idx
  have bits := h.read
  have forth := hφ.unlam
  have back := hφ'.unlam
  have write : PTime (ext enc X) fun x i => bit ((φ x.1).symm i) x.2 := by ptime
  have read : PTime (ext enc fun t => Str (Fintype.card (Idx (X t)))) fun z i => z.2 (φ z.1 i) := by ptime
  exact ⟨fun t => Fintype.card (Idx (X t)), fun t => (bitsEquiv (X t)).toEquiv.trans ((φ t).arrowCongr (.refl F2)), by ptime,
    write, PTime.bitsEquiv_symm (by ptime) read⟩

variable {X : ℕ → Type} [∀ t, Coded (X t)] (S : Spelling X) {α : Type} {e : α → Tree} {n : α → ℕ}

def write (t : ℕ) (x : X t) : Str (S.length t) := S.equiv t x

def read (t : ℕ) (z : Str (S.length t)) : X t := (S.equiv t).symm z

@[simp] theorem read_write (t : ℕ) (x : X t) : S.read t (S.write t x) = x := (S.equiv t).symm_apply_apply x

@[simp] theorem write_read (t : ℕ) (z : Str (S.length t)) : S.write t (S.read t z) = z := (S.equiv t).apply_symm_apply z

@[ptime] theorem ptime_length (hn : PTime e n) : PTime e fun a => S.length (n a) := S.timeLength.pull n hn

@[ptime] theorem ptime_write {x : ∀ a, X (n a)} (hn : PTime e n) (hx : PTime e x) : PTime e fun a => S.write (n a) (x a) :=
  S.timeWrite.pull (fun a => ⟨n a, x a⟩) (PTree.node hn hx)

@[ptime] theorem ptime_read {z : ∀ a, Str (S.length (n a))} (hn : PTime e n) (hz : PTime e z) :
    PTime e fun a => S.read (n a) (z a) := S.timeRead.pull (fun a => ⟨n a, z a⟩) (PTree.node hn hz)

theorem law_write (t : ℕ) [Finite (X t)] [Nonempty (X t)] : law (S.write t) = unif _ := law_bijective (S.equiv t).bijective

/-! ## Parties who look only at the last message -/

/-- The last message, read back. -/
def last (t : ℕ) (messages : List (Str (S.length t))) : X t := S.read t (messages.getLastD 0)

@[ptime] theorem ptime_last {l : ∀ a, List (Str (S.length (n a)))} (hn : PTime e n) (hl : PTime e l) :
    PTime e fun a => S.last (n a) (l a) := by unfold last; ptime

/-- Suppose that the parties compute message number `n` from the one before it by `f n` and `g n`, and that this leads
along the sequence `message`. Then these are the messages of the protocol. -/
theorem view_eq {A B K : Type} {t : ℕ} (P : Protocol A B (Str (S.length t)) K) {a : A} {b : B} {f g : ℕ → X t → X t}
    (message : ℕ → X t) (sayA : ∀ l, P.sayA a l = S.write t (f l.length (S.last t l)))
    (sayB : ∀ l, P.sayB b l = S.write t (g l.length (S.last t l))) (opening : ∀ z, f 0 z = message 0)
    (question : ∀ i, g (2 * i + 1) (message (2 * i)) = message (2 * i + 1))
    (answer : ∀ i, f (2 * i + 2) (message (2 * i + 1)) = message (2 * i + 2)) {L : ℕ} (count : P.messages = L + 1) :
    (P.view a b = fun i => S.write t (message i.val)) ∧ S.last t (P.transcript a b) = message L := by
  have latest (n : ℕ) : S.last t ((List.range (n + 1)).map fun i => S.write t (message i)) = message n := by
    simp [last, List.range_succ]
  have next (n : ℕ) : P.next a b ((List.range n).map fun i => S.write t (message i)) = S.write t (message n) := by
    rw [Protocol.next, sayA, sayB, List.length_map, List.length_range]
    rcases n with _ | n
    · rw [ite_eq_left rfl, opening]
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · rw [ite_eq_right (by omega), latest, question]
    · rw [ite_eq_left (by omega), latest, answer]
  have history (n : ℕ) : P.history a b n = (List.range n).map fun i => S.write t (message i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Protocol.history, ih, next, List.range_succ, List.map_append, List.map_singleton]
  exact ⟨funext fun i => by rw [Protocol.view, history, next], by rw [Protocol.transcript, count, history, latest]⟩

end Spelling
end WhiteBox
