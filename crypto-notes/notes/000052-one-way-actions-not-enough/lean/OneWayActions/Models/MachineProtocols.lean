import OneWayActions.Models.Assembly
import OneWayActions.Machines.Compile
import OneWayActions.Machines.Lengths

/-!
# Lists of gates cover every protocol between machines

For each `n`, a protocol between polynomial-time machines is a list of gates, and this list can be written down in polynomial
time. So an eavesdropper who breaks every list of gates breaks every such protocol, and needs no advice to do so.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography CircuitProtocol

variable {O : Oracle} {A B : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)]

/-! ## One step of a party -/

/-- The `i` messages of length `m`, each padded to length `k`, that lie on top of the wires `w`. -/
def unstack (m k i : ℕ) (w : List Bool) : List (Str m) := ((List.range i).map fun j => strOfList m (w.drop (j * k))).reverse

/-- That recovers the messages, and what lies below them is found by counting. -/
theorem unstack_stackOf {m k : ℕ} (le : m ≤ k) (messages : List (Str m)) (rest : List Bool) :
    unstack m k messages.length (stackOf (resize m k) messages ++ rest) = messages ∧
      (stackOf (resize m k) messages ++ rest).drop (messages.length * k) = rest := by
  induction messages using List.reverseRecOn with
  | nil => simp [unstack, stackOf]
  | append_singleton messages x ih =>
    have below (j : ℕ) (w : List Bool) : (listOfStr (resize m k x) ++ w).drop ((j + 1) * k) = w.drop (j * k) := by
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (length_listOfStr _)]
    simpa [unstack, List.range_succ_eq_map, Function.comp_def, below, strOfList_resize_append le] using ih

/-- Whatever a party computes efficiently from its secret and the messages, a program computes from the wires. -/
theorem exists_putsOnTop {Y : ℕ → Type} [∀ n, Coded (Y n)] {r m k : ℕ → ℕ} (hm : OTime enc m fun _ => O) (hk : PTime enc k)
    (le : ∀ n, m n ≤ k n) {secret : ∀ n, Str (r n) → A n} (hr : PTime enc r) (hsecret : O.Efficient secret)
    {f : ∀ n, A n → List (Str (m n)) → Y n} (hf : O.Efficient fun n => (f n).uncurry) {write : ∀ n, Y n → List Bool}
    (hwrite : Efficient write) :
    ∃ Q : ℕ → ℕ → StraightLine, Efficient Q ∧
      ∀ n, O.PutsOnTop (resize (m n) (k n)) (Q n) fun c t => write n (f n (secret n c) t) := by
  -- The parameters are `n`, the number of messages so far, and the wires.
  let code := ext (ext (enc : ℕ → Tree) fun _ => ℕ) fun _ => List Bool
  have parameter : PTime code fun q => q.1.1 := PTime.self.weaken.weaken
  have coins : PTime code fun q => strOfList (r q.1.1) (q.2.drop (q.1.2 * k q.1.1)) := by unfold code; ptime
  have chunks : PTime (ext code fun _ => ℕ) fun q => unstack q.2 (k q.1.1.1) q.1.1.2 q.1.2 := by unfold code unstack; ptime
  have messages : OTime code (fun q => unstack (m q.1.1) (k q.1.1) q.1.2 q.2) fun _ => O :=
    (hm.pull _ parameter).andThen (chunks.pull (fun q => ⟨q, m q.1.1⟩) PTree.self).oTime
  have result := hf.call parameter ((hsecret.call parameter coins.oTime).pair messages)
  obtain ⟨Q, hQ, turns⟩ := unrolls_of_oTime (e := ext (enc : ℕ → Tree) fun _ => ℕ) (k := fun p => p.2 * k p.1 + r p.1)
    (fun p w => write p.1 (f p.1 (secret p.1 (strOfList _ (w.drop (p.2 * k p.1)))) (unstack _ (k p.1) p.2 w)) ++ w)
    (by ptime) (result.apply (fun q y => write q.1.1 y ++ q.2) ((hwrite.call parameter.weaken .var).append PTime.var.weaken))
  refine ⟨fun n i => Q ⟨n, i⟩, efficient_iff.2 hQ, fun n c t => ?_⟩
  simpa [unstack_stackOf (le n) t (listOfStr c)] using
    turns ⟨n, t.length⟩ (stackOf (resize (m n) (k n)) t ++ listOfStr c) (by simp [stackOf])

/-! ## The whole protocol -/

section
variable {α : Type} {e : α → Tree}

theorem Step.ptime_gate {f : α → Bool → Bool → Bool} {i j : α → ℕ} (hf : PTime e f) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => Step.gate (f a) (i a) (j a) :=
  show PTime e fun a => (.inr (.inl (f a, i a, j a)) : Unit ⊕ _ ⊕ Unit) from (hf.pair (hi.pair hj)).inl.inr

theorem Step.ptime_ask {wires : α → List ℕ} (h : PTime e wires) : PTime e fun a => Step.ask (wires a) :=
  show PTime e fun a => (.inr (.inr (.inl (wires a))) : Unit ⊕ Unit ⊕ List ℕ ⊕ Unit) from h.inl.inr.inr

theorem Step.ptime_send {i : α → ℕ} (h : PTime e i) : PTime e fun a => Step.send (i a) :=
  show PTime e fun a => (.inr (.inr (.inr (i a))) : Unit ⊕ Unit ⊕ Unit ⊕ ℕ) from h.inr.inr.inr

end

variable {m : ℕ → ℕ} {P : ∀ n, Protocol (A n) (B n) (Str (m n)) F2}

/-- A machine finds the length of the messages by computing one. -/
theorem Oracle.Runs.length (h : O.Runs P) : OTime enc m fun _ => O := by
  obtain ⟨secret, hsecret⟩ := (draws_iff.1 h.secretA).exists_oTime
  exact oTime_length (h.sayA.call PTime.self (hsecret.pair PTime.nil.oTime))

/-- **A protocol between machines is a list of gates,** with the same keys, and the same messages padded to `k n` bits. -/
theorem Oracle.Runs.exists_circuitProtocol (h : O.Runs P) : ∃ (C : ℕ → CircuitProtocol) (k : ℕ → ℕ),
    PTime enc C ∧ PTime enc k ∧ ∀ n, ((C n).run O).map (fun r => (r.transcript, r.key alice, r.key bob)) =
      (P n).outcome.map fun o => ((stackOf (resize _ (k n)) (List.ofFn o.1)).reverse, F2.toBool o.2.1, F2.toBool o.2.2) := by
  obtain ⟨k, hk, le⟩ := (pbound_of_oTime h.length).exists_ptime
  obtain ⟨rA, secretA, hrA, hA, lawA⟩ := h.secretA
  obtain ⟨rB, secretB, hrB, hB, lawB⟩ := h.secretB
  replace hrA := hrA.ptime
  replace hrB := hrB.ptime
  have messages := h.messages.ptime
  have writeMessage : Efficient fun n (x : Str (m n)) => listOfStr (resize (m n) (k n) x) := by
    simp only [resize_eq_strOfList]
    exact Cryptography.efficient_iff.2 (ptime_listOfStr (ptime_strOfList hk.weaken (ptime_listOfStr .var)))
  have writeKey : Efficient fun (_ : ℕ) (key : F2) => [F2.toBool key] := Cryptography.efficient_iff.2 (by ptime)
  -- Unroll the four machines, and assemble their programs.
  obtain ⟨sayA, hsayA, saysA⟩ := exists_putsOnTop h.length hk le hrA hA h.sayA writeMessage
  obtain ⟨sayB, hsayB, saysB⟩ := exists_putsOnTop h.length hk le hrB hB h.sayB writeMessage
  obtain ⟨keyA, hkeyA, keysA⟩ := exists_putsOnTop h.length hk le hrA hA h.keyA writeKey
  obtain ⟨keyB, hkeyB, keysB⟩ := exists_putsOnTop h.length hk le hrB hB h.keyB writeKey
  refine ⟨fun n => assemble (rA n) (rB n) (k n) (P n).messages (fun p i => bif p then sayB n i else sayA n i)
    fun p i => bif p then keyB n i else keyA n i, k, ?_, hk,
    fun n => run_assemble (saysA n) (saysB n) (lawA n) (lawB n) (keysA n) (keysB n)⟩
  unfold assemble conversation toss compute announce speaker
  ptime [Step.ptime_gate, Step.ptime_ask, Step.ptime_send, hsayA.call, hsayB.call, hkeyA.call, hkeyB.call]

/-- The universal eavesdropper, run on that list of gates, guesses Bob's key whenever the parties agree. -/
theorem Oracle.BreaksEveryProtocol.exists_eavesdropper (breaks : O.BreaksEveryProtocol) (h : O.Runs P) :
    ∃ eve : (Σ n, List (Str (m n))) → Law F2, O.Draws eve ∧
      ∀ n, (P n).error ≤ 0.02 → 0.6 < (P n).outcome.ex fun o => (eve ⟨n, List.ofFn o.1⟩).pr (· = o.2.2) := by
  obtain ⟨eve, draws, wins⟩ := breaks
  obtain ⟨C, k, hC, hk, same⟩ := h.exists_circuitProtocol
  have input : PTime (ext enc fun n => List (Str (m n))) fun x => (C x.1, (stackOf (resize _ (k x.1)) x.2).reverse) := by
    simp only [stackOf, resize_eq_strOfList]
    ptime
  refine ⟨_, draws_iff.2 ((draws.call input).map (fun _ => F2.ofBool) PTime.var.f2OfBool.oTime), fun n correct => ?_⟩
  rw [Protocol.error_eq_outcome] at correct
  have agree : 0.98 ≤ ((C n).run O).pr fun r => r.key alice = r.key bob :=
    calc 0.98 ≤ (P n).outcome.pr fun o => o.2.1 = o.2.2 := by linarith [(P n).outcome.pr_not fun o => o.2.1 = o.2.2]
      _ ≤ (P n).outcome.pr fun o => F2.toBool o.2.1 = F2.toBool o.2.2 := Law.pr_mono _ fun _ => congrArg _
      _ = _ := congrArg (Law.pr · fun o : List Bool × Bool × Bool => o.2.1 = o.2.2) (same n).symm
  calc 0.6 < ((C n).run O).ex fun r => (eve (C n, r.transcript)).pr (· = r.key bob) := wins _ agree
    _ = (P n).outcome.ex fun o => (eve (C n, (stackOf (resize _ (k n)) (List.ofFn o.1)).reverse)).pr (· = F2.toBool o.2.2) :=
      congrArg (Law.ex · fun o : List Bool × Bool × Bool => (eve (C n, o.1)).pr (· = o.2.2)) (same n)
    _ ≤ _ := Law.ex_mono _ fun o => by
      rw [Law.pr_map]
      exact Law.pr_mono _ fun b right => by rw [right, F2.ofBool_toBool]

end OneWayActions
