import Vrf.Hash.Proof.Paths
import Common.OracleGames.Proof.CountLaw
/-! Counts of hashes in walk, climb, node and siblings. -/
namespace Vrf.Hash
open Common
variable {N α β Q σ : Type} {R : Q → Type}
/-- A count on computations that adds along bind. -/
structure Cost (M : Type → Type _) [Monad M] where
  le : {α : Type} → M α → ℕ → Prop
  pure : ∀ {α} (a : α), le (pure a) 0
  bind : ∀ {α β} {p : M α} {f : α → M β} {a b}, le p a → (∀ x, le (f x) b) → le (p >>= f) (a + b)
  mono : ∀ {α} {p : M α} {a b}, le p a → a ≤ b → le p b
theorem calls_seq {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a b} (h : Law.Calls o p a)
    (k : ∀ x, Law.Calls o (f x) b) : Law.Calls o (p >>= f) (a + b) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right ..) fun x _ hm => Law.calls_mono (k x) (by omega))
theorem calls_call (o : Q → Bool) (x : Q) : Law.Calls o (call x : Prog Q R _) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
def Cost.calls (R : Q → Type) (o : Q → Bool) : Cost (Prog Q R) :=
  ⟨fun p n => Law.Calls o p n, fun _ => trivial, calls_seq, Law.calls_mono⟩
def Cost.state (σ : Type) (R : Q → Type) (o : Q → Bool) : Cost (StateT σ (Prog Q R)) :=
  ⟨fun p n => ∀ s, Law.Calls o (p s) n, fun _ _ => trivial, fun h k s => calls_seq (h s) fun x => k x.1 x.2,
    fun h l s => Law.calls_mono (h s) l⟩
namespace Cost
variable {M : Type → Type _} [Monad M] (C : Cost M)
theorem bind_pure {p : M α} {f : α → β} {a} (h : C.le p a) : C.le (p >>= fun x => Pure.pure (f x)) a := C.bind h fun _ => C.pure _
theorem map [LawfulMonad M] {p : M α} (f : α → β) {a} (h : C.le p a) : C.le (f <$> p) a := by
  rw [← bind_pure_comp]; exact C.bind_pure h
theorem ite {c : Prop} [Decidable c] {p q : M α} {a} (h : C.le p a) (k : C.le q a) : C.le (if c then p else q) a := by
  split <;> assumption
theorem walk {s : ℕ → N → M N} {a} (h : ∀ i x, C.le (s i x) a) (j : ℕ) (x : N) : C.le (walk s j x) (a * j) := by
  induction j generalizing x with
  | zero => exact C.pure _
  | succ j ih => exact C.mono (C.bind (h _ _) ih) (by rw [Nat.mul_succ]; omega)
variable {par : ℕ → ℕ → N → N → M N} {leaf : ℕ → M N} {a b : ℕ} (h : ∀ l i x y, C.le (par l i x y) a) (k : ∀ i, C.le (leaf i) b)
include h
theorem climb (l c : ℕ) (x : N) (p : List N) : C.le (climb par l c x p) (a * p.length) := by
  induction p generalizing l c x with
  | nil => exact C.pure _
  | cons s p ih => exact C.mono (C.bind (C.ite (h ..) (h ..)) fun _ => ih ..) (by rw [List.length_cons, Nat.mul_succ]; omega)
include k
theorem node (l i : ℕ) : C.le (node par leaf l i) (a * (2 ^ l - 1) + b * 2 ^ l) := by
  induction l generalizing i with
  | zero => exact C.mono (k i) (by simp)
  | succ l ih =>
    refine C.mono (C.bind (ih _) fun _ => C.bind (ih _) fun _ => h ..) (le_of_eq ?_)
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ l = m + 1 := ⟨2 ^ l - 1, by have := Nat.two_pow_pos l; omega⟩
    rw [pow_succ, hm, show (m + 1) * 2 - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]; ring
theorem siblings [LawfulMonad M] (n c : ℕ) : C.le (siblings par leaf n c) ((a + b) * (2 ^ n - 1)) := by
  unfold Hash.siblings
  induction n with
  | zero => simpa using C.pure _
  | succ n ih =>
    rw [List.range_succ, List.mapM_append]
    refine C.mono (C.bind ih fun _ => C.bind_pure (a := a * (2 ^ n - 1) + b * 2 ^ n) ?_) ?_
    · simp only [List.mapM_cons, List.mapM_nil, pure_bind]; exact C.bind_pure (C.node h k ..)
    · obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩
      rw [pow_succ, hm, show (m + 1) * 2 - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]; nlinarith
end Cost
end Vrf.Hash
