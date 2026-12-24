import AnyHardCode.Protocol.Sessions

/-! # Conversations

A conversation is a protocol as one would describe it on paper: the parties make their random choices when they need
them, and Bob remembers what he has done. Here we let them draw all their coins in advance. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

/-- In each round Alice answers Bob's last message, and Bob answers her and updates his memory. She begins as if he had
said `hello`. -/
structure Conversation (A B M N : Type) : Type where
  rounds : ℕ
  secretA : Law A
  secretB : Law B
  hello : N
  alice : A → N → Law M
  bob : B → M → Law (B × N)
  keyA : A → N → F2
  keyB : B → F2

namespace Conversation
variable {A B M N : Type} (C : Conversation A B M N)

/-- The last `k` rounds, given Bob's memory and his last message. -/
def rest (a : A) : ℕ → B × N → Law (Session (M ⊕ N))
  | 0, s => .pure ([], C.keyA a s.2, C.keyB s.1)
  | k + 1, s => (C.alice a s.2).bind fun m => (C.bob s.1 m).bind fun s' =>
    (rest a k s').map fun o => (.inl m :: .inr s'.2 :: o.1, o.2)

/-- The distribution of the sessions. -/
protected def sessions : Law (Session (M ⊕ N)) :=
  C.secretA.bind fun a => C.secretB.bind fun b => C.rest a C.rounds (b, C.hello)

/-- No transcript has more than `W` bits. -/
def Fits [Coded M] [Coded N] (W : ℕ) : Prop := ∀ o ∈ C.sessions.support, codeLength o.1 ≤ W

/-! ## Coins drawn in advance -/

/-- A list of `k` independent uniform elements. -/
def coins (U : Type) [Finite U] [Nonempty U] (k : ℕ) : Law (List U) := ((unif U).iid (Fin k)).map fun u => List.ofFn u

theorem coins_succ (U : Type) [Finite U] [Nonempty U] (k : ℕ) :
    coins U (k + 1) = (unif U).bind fun c => (coins U k).map (c :: ·) := by
  simp [coins, Law.pi_finCons]

variable {U V : Type} [Zero U] [Zero V] (f : A → N → U → M) (g : B → M → V → B × N)

/-- The messages of the first `k` rounds, and Bob's memory and last message, when the coins are `u` and `v`. -/
def play (a : A) (u : List U) (v : List V) (s : B × N) : ℕ → List (M ⊕ N) × B × N
  | 0 => ([], s)
  | k + 1 =>
    let m := f a (play a u v s k).2.2 (u.getD k 0)
    let s' := g (play a u v s k).2.1 m (v.getD k 0)
    ((play a u v s k).1 ++ [.inl m, .inr s'.2], s')

theorem play_cons (a : A) (c : U) (d : V) (u v) (s : B × N) (k : ℕ) :
    play f g a (c :: u) (d :: v) s (k + 1) =
      (.inl (f a s.2 c) :: .inr (g s.1 (f a s.2 c) d).2 :: (play f g a u v (g s.1 (f a s.2 c) d) k).1,
        (play f g a u v (g s.1 (f a s.2 c) d) k).2) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [play, ih]; rfl

/-- Bob recomputes his memory and his last message from Alice's messages. -/
def replay (s : B × N) (v : List V) (t : List (M ⊕ N)) : B × N :=
  ((t.filterMap fun m => m.getLeft?).zipIdx 0).foldl (fun s m => g s.1 m.1 (v.getD m.2 0)) s

variable [Finite U] [Nonempty U] [Finite V] [Nonempty V] (μ : Law A) (ν : Law B)

/-- The conversation as a protocol, with secrets from `μ` and `ν` and with turns computed from coins by `f` and `g`. -/
def protocol : Protocol (A × List U) (B × List V) (M ⊕ N) F2 where
  secretA := μ.prod (coins U C.rounds)
  secretB := ν.prod (coins V C.rounds)
  messages := 2 * C.rounds
  sayA a t := .inl (f a.1 ((t.filterMap fun m => m.getRight?).getLastD C.hello) (a.2.getD (t.length / 2) 0))
  sayB b t := .inr (replay g (b.1, C.hello) b.2 t).2
  keyA a t := C.keyA a.1 ((t.filterMap fun m => m.getRight?).getLastD C.hello)
  keyB b t := C.keyB (replay g (b.1, C.hello) b.2 t).1

theorem history_protocol (a : A) (b : B) (u : List U) (v : List V) (k : ℕ) :
    let r := play f g a u v (b, C.hello) k
    (C.protocol f g μ ν).history (a, u) (b, v) (2 * k) = r.1 ∧ r.1.length = 2 * k ∧
      (r.1.filterMap fun m => m.getLeft?).length = k ∧
      (r.1.filterMap fun m => m.getRight?).getLastD C.hello = r.2.2 ∧ replay g (b, C.hello) v r.1 = r.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨history, length, count, last, memory⟩ := ih
    simp only [Nat.mul_succ, Protocol.history, history, play]
    generalize play f g a u v (b, C.hello) k = r at *
    have step (m : M) (l : List (M ⊕ N)) (hl : (l.filterMap fun m => m.getLeft?) = [m]) :
        replay g (b, C.hello) v (r.1 ++ l) = g r.2.1 m (v.getD k 0) := by
      rw [replay, List.filterMap_append, hl, List.zipIdx_append, List.foldl_append, ← replay, memory, count, Nat.zero_add]
      rfl
    have alice : (C.protocol f g μ ν).next (a, u) (b, v) r.1 = .inl (f a r.2.2 (u.getD k 0)) := by
      rw [Protocol.next, ite_eq_left (by omega)]
      simp only [protocol, last, show r.1.length / 2 = k by omega]
    refine ⟨?_, by simp [length], ?_, ?_, step _ _ rfl⟩
    · rw [alice, Protocol.next, ite_eq_right (by simp only [List.length_append, List.length_singleton]; omega)]
      simp only [protocol, step _ [.inl (f a r.2.2 (u.getD k 0))] rfl, List.append_assoc]
      rfl
    · rw [List.filterMap_append, List.length_append, count]
      rfl
    · rw [List.filterMap_append]
      exact List.getLastD_concat

variable {C f g μ ν} {ε : ℝ} (alice : ∀ a n, Close ε (law (f a n)) (C.alice a n))
  (bob : ∀ b m, Close ε (law (g b m)) (C.bob b m))
include alice bob

theorem close_rest (a : A) (k : ℕ) (s : B × N) :
    Close (2 * k * ε) ((coins U k).bind fun u => (coins V k).map fun v =>
      ((play f g a u v s k).1, C.keyA a (play f g a u v s k).2.2, C.keyB (play f g a u v s k).2.1)) (C.rest a k s) := by
  induction k generalizing s with
  | zero => exact .of_eq (by simp [play, rest]) (by simp)
  | succ k ih =>
    have h := (alice a s.2).bind_bind fun m => (bob s.1 m).bind_bind fun s' =>
      (ih s').map fun o => (Sum.inl m :: Sum.inr s'.2 :: o.1, o.2)
    refine ((Close.of_eq ?_ le_rfl).trans h).mono (le_of_eq (by push_cast; ring))
    -- Without the proofs of these rewritings, the kernel would take a long time.
    simp -implicitDefEqProofs only [coins_succ, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map, law_bind, play_cons]
    exact Law.bind_congr _ fun c => Law.bind_comm ..

theorem close_protocol (secretA : Close ε μ C.secretA) (secretB : Close ε ν C.secretB) :
    Close (2 * (C.rounds + 1) * ε) (sessions (C.protocol f g μ ν)) C.sessions := by
  have h := secretA.bind_bind fun a => secretB.bind_bind fun b => close_rest alice bob a C.rounds (b, C.hello)
  refine ((Close.of_eq ?_ le_rfl).trans h).mono (le_of_eq (by ring))
  refine Eq.trans ?_ (Law.bind_congr μ fun a => Law.bind_comm ..)
  refine Law.ext' fun φ => μ.ex_congr fun a => (coins U C.rounds).ex_congr fun u => ν.ex_congr fun b =>
    (coins V C.rounds).ex_congr fun v => congrArg φ ?_
  obtain ⟨history, -, -, last, memory⟩ := history_protocol C f g μ ν a b u v C.rounds
  replace history : (C.protocol f g μ ν).transcript (a, u) (b, v) = _ := history
  simp only [history]
  simp only [protocol, last, memory]

end Conversation
end AnyHardCode
