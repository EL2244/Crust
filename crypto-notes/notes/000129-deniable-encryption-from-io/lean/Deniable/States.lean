import Deniable.FakeStates
import Deniable.Pads
import Deniable.RealStates

/-!
# The protocol, in terms of the parties' states

Here each party is handed a state, and a coerced party shows a state. This is the whole protocol but for the dealers, which
turn randomness into states and back. Whoever lies, what is shown looks like something made from the two claimed plaintexts
alone (`shown_alike_ideal`).
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

variable {ℓ : Length} {n : ℕ}

/-- A position, its right co-path, and `ℓ` bits. Alice's chain outputs `(x, R, y)` for the pad `y`, and she sends `(x, R, y ⊕ m)`. -/
abbrev Result (ℓ : Length) (n : ℕ) : Type := Leaf n × Copath n × Str (ℓ n)

/-- Adds a plaintext to the last part. -/
def mask (m : Str (ℓ n)) (r : Result ℓ n) : Result ℓ n := (r.1, r.2.1, r.2.2 + m)

variable (ℓ n) in
/-- A uniform position, right co-path and pad. -/
def randomResult : Law (Result ℓ n) := do
  let x ← unif (Leaf n)
  let R ← randomRight x
  let y ← unif (Str (ℓ n))
  pure (x, R, y)

theorem mask_mask (m : Str (ℓ n)) (r : Result ℓ n) : mask m (mask m r) = r := by simp only [mask, add_add_cancel_right]

/-- The one-time pad. -/
theorem randomResult_mask (m : Str (ℓ n)) : (randomResult ℓ n).map (mask m) = randomResult ℓ n :=
  (unif _).bind_congr fun x => (randomRight x).bind_congr fun R => law_comp (law_add_right m) (x, R, ·)

/-- A tree of pads, and a chain of keys whose plaintexts are the nodes of that tree. -/
structure States (ℓ : Length) where
  tree : PadTree ℓ
  chain : Chain Node (Result ℓ)
  extend_eq : ∀ {n} (V : Node n) t, chain.extend (V, t) = tree.extend V t
  finish_eq : ∀ {n} (V : Node n), chain.finish V = tree.finish V

theorem Assumptions.states (h : Assumptions) (ℓ : Length) : Nonempty (States ℓ) := by
  obtain ⟨T⟩ := h.padTree ℓ
  obtain ⟨_, ⟨nodes⟩⟩ := writable (X := Node) (fun _ => root 0) (.prod (.list (by ptime) PTime.self.pbound) (by ptime))
  obtain ⟨E, keys⟩ := h.programmable_keys nodes
  obtain ⟨S, rfl, extend, finish⟩ : ∃ S : Links Node (Result ℓ), S.E = E ∧
      (∀ n (V : Node n) t, S.extend (V, t) = T.extend V t) ∧ ∀ n (V : Node n), S.finish V = T.finish V :=
    ⟨⟨⟨fun p => T.extend p.1 p.2, by ptime⟩, ⟨T.finish, by polytime⟩, nodes.bounded, by ptime, E⟩,
      rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  -- The functions encrypt under `E` itself, as compactness allows.
  obtain ⟨_, ⟨F⟩⟩ := keys _ S.Wire (fun {n} => S.link (n := n)) (by ptime) (by ptime) (writable fun _ => .inl 0)
  exact ⟨T, ⟨S, F⟩, extend _, finish _⟩

namespace States
variable (P : States ℓ)

/-- The first message: the two public keys of Alice's first layer. -/
abbrev First (n : ℕ) : Type := Option (Str (P.chain.E.pk n) × Str (P.chain.E.pk n))

/-- Bob's state: the second message, and his program for the pads. -/
abbrev BobState (n : ℕ) : Type := P.chain.Wire n × Str (P.tree.size n)

/-! ## What the parties do (Constructions 7.2, 7.3 and 7.6) -/

/-- `S_A`. Alice's keys spell out a random number. -/
def dealAlice (n : ℕ) : Law (P.chain.State n) := do
  let b ← unif (Str n)
  P.chain.deal n (List.ofFn b)

/-- `S_B`. Bob gets a program for a new tree of pads, and two ciphertexts that lead down from its root. -/
def dealBob (n : ℕ) (μ₁ : P.First n) : Law (P.BobState n) := do
  let k ← unif (Seed n)
  let μ₂ ← P.chain.link μ₁ (root k)
  let D ← P.tree.program k
  pure (μ₂, D)

/-- What Alice's chain makes of the second message. -/
def result (A : P.chain.State n) (μ₂ : P.chain.Wire n) : Result ℓ n := (P.chain.evaluate A μ₂).elim (fun _ => 0) fun r => r

/-- The third message. -/
def reply (A : P.chain.State n) (m : Str (ℓ n)) (μ₂ : P.chain.Wire n) : Result ℓ n := mask m (P.result A μ₂)

/-- Bob decrypts with the pad at the announced position. -/
def unmask (D : Str (P.tree.size n)) (μ₃ : Result ℓ n) : Str (ℓ n) := μ₃.2.2 + P.tree.iO.run (D, μ₃.1)

/-- Alice adds one to her counter. She finds what to put under her new spares from the right co-path in the third message. -/
def fakeAlice (A : P.chain.State n) (m' : Str (ℓ n)) (μ₂ : P.chain.Wire n) (μ₃ : Result ℓ n) : Law (P.chain.State n) :=
  P.chain.update (List.ofFn fun i => P.tree.nextBlock μ₃.1 μ₃.2.1 i) (mask m' μ₃) A μ₂

/-- Bob forges a program that has the false pad at the announced position. -/
def fakeBob (m' : Str (ℓ n)) (μ₃ : Result ℓ n) : Law (Str (P.tree.size n)) := P.tree.forge μ₃.1 μ₃.2.1 (μ₃.2.2 + m')

/-- The states of the two parties. -/
def real (n : ℕ) : Law (P.chain.State n × P.BobState n) := do
  let A ← P.dealAlice n
  let B ← P.dealBob n (firstKeys A)
  pure (A, B)

/-- The third message, and the states that the parties show. These contain the first two messages. -/
def shown (m : Str (ℓ n)) (α β : Option (Str (ℓ n))) :
    P.chain.State n × P.BobState n → Law (Result ℓ n × P.chain.State n × P.BobState n)
  | (A, μ₂, D) => do
    let A' ← α.elim (pure A) fun m' => P.fakeAlice A m' μ₂ (P.reply A m μ₂)
    let D' ← β.elim (pure D) fun m' => P.fakeBob m' (P.reply A m μ₂)
    pure (P.reply A m μ₂, A', μ₂, D')

/-! ## What the simulator does -/

/-- A simulated state with a uniform counter, and a second message on which it has the result `r`. -/
def simulateAlice (r : Result ℓ n) : Law (P.chain.State n × P.chain.Wire n) := do
  let b ← unif (Str n)
  P.chain.simulate b (P.tree.nextBlock r.1 r.2.1) r

/-- States for both parties that are made from a random result, with no tree behind it. -/
def simulated (n : ℕ) : Law (P.chain.State n × P.BobState n) := do
  let r ← randomResult ℓ n
  let (A, μ₂) ← P.simulateAlice r
  let D ← P.tree.forge r.1 r.2.1 r.2.2
  pure (A, μ₂, D)

/-- A random third message, with a state that explains it as `mA` for Alice and one that explains it as `mB` for Bob. -/
def ideal (mA mB : Str (ℓ n)) : Law (Result ℓ n × P.chain.State n × P.BobState n) := do
  let μ₃ ← randomResult ℓ n
  let (A, μ₂) ← P.simulateAlice (mask mA μ₃)
  let D ← P.fakeBob mB μ₃
  pure (μ₃, A, μ₂, D)

/-! ## Running times -/

section
variable {γ : Type} {e : γ → Tree} {n : γ → ℕ} {A : ∀ a, P.chain.State (n a)} {m m' : ∀ a, Str (ℓ (n a))}
  {μ₂ : ∀ a, P.chain.Wire (n a)} {r : ∀ a, Result ℓ (n a)} (hn : PTime e n)
include hn

@[ptime] theorem reply_time (hA : PTime e A) (hm : PTime e m) (h₂ : PTime e μ₂) : PTime e fun a => P.reply (A a) (m a) (μ₂ a) := by
  polytime

@[ptime] theorem fakeAlice_time (hA : PTime e A) (hm : PTime e m) (h₂ : PTime e μ₂) (hr : PTime e r) :
    PSample e fun a => P.fakeAlice (A a) (m a) (μ₂ a) (r a) := by
  polytime

@[ptime] theorem fakeBob_time (hm : PTime e m) (hr : PTime e r) : PSample e fun a => P.fakeBob (m a) (r a) := by polytime

@[ptime] theorem simulateAlice_time (hr : PTime e r) : PSample e fun a => P.simulateAlice (r a) := by polytime

@[ptime] theorem ideal_time (hm : PTime e m) (hm' : PTime e m') : PSample e fun a => P.ideal (m a) (m' a) := by polytime

end

/-! ## The proof -/

theorem descend_root (k : Seed n) (x : Leaf n) {i : ℕ} (le : i ≤ n) :
    P.chain.descend (root k) x i = P.tree.node k ((List.ofFn x).take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Chain.descend, take_ofFn_succ x ⟨i, le⟩, List.foldl_append, ← P.tree.extend_node k (by simp), ← ih (by omega)]
    exact P.extend_eq _ _

/-- **Lemma 8.1,** for the tree of pads. Unless a block overflows, what the spares open is known from the right co-path. -/
theorem honest_alike (k : ∀ n, Seed n) (b : ∀ n, Str n) :
    (fun n => P.chain.honest (List.ofFn (b n)) (root (k n))) ≋
    (fun n => do
      let x ← unif (Leaf n)
      P.chain.simulate (b n) (P.tree.nextBlock x (P.tree.right (k n) x)) (x, P.tree.right (k n) x, P.tree.pad (k n) x)) := by
  refine (P.chain.honest_alike_simulate b _).trans <| .fix_unless (rare_exists ⟨fun n => n, .self⟩ rare_overflow)
    fun x _ fits => .of_eventuallyEq (fits.mono fun n fits => ?_)
  have spares : P.chain.neighbour (root (k n)) (x n) = P.tree.nextBlock (x n) (P.tree.right (k n) (x n)) := funext fun i => by
    rw [Chain.neighbour, P.descend_root _ _ i.2.le, P.extend_eq, P.tree.extend_node _ (by simp),
      P.tree.nextBlock_eq _ _ fun ones => fits ⟨i, ones⟩]
  rw [spares, P.descend_root _ _ le_rfl, List.take_of_length_le (by simp), P.finish_eq, P.tree.finish_node]

/-- **Lemma 8.3,** for the states. Once Alice's state is simulated, the tree enters it only through one co-path and one pad, so
Bob's program looks forged. -/
theorem real_alike_simulated : P.real ≋ P.simulated :=
  calc P.real
    _ ≋ (fun n => do
        let k ← unif (Seed n); let b ← unif (Str n)
        let p ← P.chain.honest (List.ofFn b) (root k)
        let D ← P.tree.program k
        pure (p.1, p.2, D)) := .of_eq (by reorder [real, dealAlice, dealBob, Chain.honest])
    _ ≋ (fun n => do
        let k ← unif (Seed n); let b ← unif (Str n); let x ← unif (Leaf n)
        let p ← P.chain.simulate b (P.tree.nextBlock x (P.tree.right k x)) (x, P.tree.right k x, P.tree.pad k x)
        let D ← P.tree.program k
        pure (p.1, p.2, D)) :=
      .fix fun k _ => .fix fun b _ => (P.honest_alike k b).reduce (fun n p => (P.tree.program (k n)).map (p.1, p.2, ·)) (by advice [k])
    _ ≋ (fun n => do
        let x ← unif (Leaf n); let k ← unif (Seed n)
        let D ← P.tree.program k
        let p ← P.simulateAlice (x, P.tree.right k x, P.tree.pad k x)
        pure (p.1, p.2, D)) := .of_eq (by reorder [simulateAlice])
    _ ≋ (fun n => do
        let x ← unif (Leaf n); let R ← randomRight x; let y ← unif (Str (ℓ n))
        let D ← P.tree.forge x R y
        let p ← P.simulateAlice (x, R, y)
        pure (p.1, p.2, D)) :=
      .fix fun x _ => (P.tree.program_alike_forged x).reduce
        (fun n q => (P.simulateAlice (x n, q.2)).map fun p => (p.1, p.2, q.1)) (by advice [x])
    _ ≋ P.simulated := .of_eq (by reorder [simulated, randomResult])

theorem result_simulateAlice {r : Result ℓ n} {p} (mem : p ∈ (P.simulateAlice r).support) : P.result p.1 p.2 = r :=
  let ⟨_, _, mem⟩ := Law.mem_support_bind.1 mem
  congrArg (Sum.elim _ _) (Chain.evaluate_simulate mem)

/-- Bob's program has a different pad from Alice's, at her position. -/
def Mismatch (s : P.chain.State n × P.BobState n) : Prop :=
  P.tree.iO.run (s.2.2, (P.result s.1 s.2.1).1) ≠ (P.result s.1 s.2.1).2.2

/-- **Proposition 8.4,** for the states. A mismatch can be tested, and never happens in the simulation. -/
theorem rare_mismatch : Negligible fun n => (P.real n).pr P.Mismatch := by
  refine P.real_alike_simulated.rare (fun _ => P.Mismatch) (by advice) fun n s mem => ?_
  simp only [simulated, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at mem
  obtain ⟨r, _, p, alice, D, bob, rfl⟩ := mem
  simp only [Mismatch, P.result_simulateAlice alice, P.tree.run_forge bob, ne_eq, not_not]

/-- Whether or not Alice lies, the state that she shows looks simulated for the plaintext that she claims. -/
theorem alice_alike (m : ∀ n, Str (ℓ n)) (α : ∀ n, Option (Str (ℓ n))) (μ₃ : ∀ n, Result ℓ n) :
    (fun n => do
      let p ← P.simulateAlice (mask (m n) (μ₃ n))
      let A ← (α n).elim (pure p.1) fun m' => P.fakeAlice p.1 m' p.2 (μ₃ n)
      pure (A, p.2)) ≋ fun n => P.simulateAlice (mask ((α n).getD (m n)) (μ₃ n)) :=
  (P.chain.lie_alike (fun n => P.tree.nextBlock (μ₃ n).1 (μ₃ n).2.1) (fun n => mask (m n) (μ₃ n))
    fun n => mask ((α n).getD (m n)) (μ₃ n)).or_eq fun n => by
      cases α n
      exacts [.inr rfl, .inl ⟨rfl, rfl⟩]

/-- **Theorem 8.5,** for the states. -/
theorem shown_alike_ideal (m : ∀ n, Str (ℓ n)) (α β : ∀ n, Option (Str (ℓ n))) :
    (fun n => P.real n >>= P.shown (m n) (α n) (β n)) ≋ fun n => P.ideal ((α n).getD (m n)) ((β n).getD (m n)) :=
  calc _
    _ ≋ fun n => P.simulated n >>= P.shown (m n) (α n) (β n) := P.real_alike_simulated.replace (by advice [m, α, β])
    -- The third message is random, and Bob's program is forged whether or not he lies.
    _ ≋ (fun n => do
        let μ₃ ← randomResult ℓ n
        let p ← P.simulateAlice (mask (m n) μ₃)
        let A ← (α n).elim (pure p.1) fun m' => P.fakeAlice p.1 m' p.2 μ₃
        let D ← P.fakeBob ((β n).getD (m n)) μ₃
        pure (μ₃, A, p.2, D)) := .of_eq fun n => by
      conv_lhs => rw [simulated, ← randomResult_mask (m n)]
      simp only [Law.bind_eq, Law.pure_eq, Law.map_bind, Law.bind_bind, Law.pure_bind]
      refine Law.bind_congr _ fun μ₃ => Law.bind_congr_support _ fun p mem => ?_
      simp only [shown, reply, P.result_simulateAlice mem, mask_mask]
      cases β n <;> reorder [Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some, fakeBob, mask]
    _ ≋ _ := .fix fun μ₃ _ => (P.alice_alike m α μ₃).replace (by advice [m, β, μ₃])

end States
end Deniable
