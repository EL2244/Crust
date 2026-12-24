import AnyHardCode.Advice.Descent.Finds

/-! # Repeating a circuit

A loop with polynomially many rounds is that many copies of the circuit for one round. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Shared

variable {α : Type} {e : α → Tree} {O : α → Oracle} {Y : α → Type} [∀ a, Coded (Y a)] {good : ∀ a, Y a → Prop}

/-- A loop. Each step keeps the invariant, and lowers the rank unless it is zero. -/
theorem Finds.loop (bounded : Bounded e Y) (rank : ∀ a, Y a → ℕ) {start : ∀ a, Y a} (hstart : PTime e start)
    (invariant : ∀ a, good a (start a)) (low : PBound e fun a => rank a (start a))
    (step : Finds (sub (ext e Y) fun p => good p.1 p.2) (O ·.1.1) fun p y =>
      good p.1.1 y ∧ rank p.1.1 y ≤ rank p.1.1 p.1.2 - 1) : Finds e O fun a y => good a y ∧ rank a y = 0 := by
  -- The wires carry the situation together with the current value.
  obtain ⟨s, _, step⟩ : Finds (sub (ext e Y) fun p => good p.1 p.2) (O ·.1.1) fun p (code : Tree) =>
      ∃ y, (good p.1.1 y ∧ rank p.1.1 y ≤ rank p.1.1 p.1.2 - 1) ∧ ext e Y ⟨p.1.1, y⟩ = code :=
    step.andThen fun _ p y found hp hy =>
      PTime.finds (y := fun b => ext e Y ⟨(p b).1.1, y b⟩) (hp.fst.node hy) fun b => ⟨_, found b, rfl⟩
  obtain ⟨b, hb, short⟩ := bounded
  obtain ⟨n, hn, large⟩ := (low.add ((PBound.size.add hb).add (.const 1))).exists_le_of_codeLength
  have := polyBounded_of_pbound hn.pbound
  have repeated : Finds (fun a => ext e Y ⟨a, start a⟩) O fun a (code : Tree) =>
      ∃ y, (good a y ∧ rank a y = 0) ∧ ext e Y ⟨a, y⟩ = code := by
    refine ⟨fun w => n w * s (n w) + n w, by fun_prop, fun E w k => ?_⟩
    obtain ⟨A, size, runs⟩ := step E (n w) (n w)
    have sizes (j : ℕ) : HasOracleCirc (fun D => (A D)^[j]) (j * s (n w)) := by
      induction j with
      | zero => exact IsProj.id.hasCirc.hasOracleCirc
      | succ j ih => exact (ih.comp size).mono (Nat.succ_mul ..).ge
    refine ⟨fun D v => resize (n w) k ((A D)^[n w] (resize w (n w) v)),
      (((sizes _).comp_proj isProj_resize).proj isProj_resize).mono (Nat.le_add_right ..), fun a oracle fits => ?_⟩
    have length (y) : codeLength (ext e Y ⟨a, y⟩) = (e a).size + (enc y).size + 1 := codeLength_eq _
    replace large := large a w ((codeLength_eq _).trans_le (show (e a).size ≤ w by linarith [length (start a)]))
    have room (y) : codeLength (ext e Y ⟨a, y⟩) ≤ n w := by linarith [length y, short a y, Nat.zero_le (rank a (start a))]
    have after (j : ℕ) : ∃ y, good a y ∧ rank a y ≤ n w - j ∧
        (A E.guess)^[j] (codeBits _ (ext e Y ⟨a, start a⟩)) = codeBits _ (ext e Y ⟨a, y⟩) := by
      induction j with
      | zero => exact ⟨_, invariant a, by omega, rfl⟩
      | succ j ih =>
        obtain ⟨y, holds, le, output⟩ := ih
        obtain ⟨_, ⟨y', ⟨holds', lower⟩, rfl⟩, -, output'⟩ := runs ⟨⟨a, y⟩, holds⟩ oracle (room y)
        exact ⟨y', holds', lower.trans (Nat.sub_le_sub_right le 1), by rw [Function.iterate_succ_apply', output]; exact output'⟩
    obtain ⟨y, holds, le, output⟩ := after (n w)
    exact ⟨_, ⟨y, ⟨holds, by omega⟩, rfl⟩, le_add_left (room y),
      by simp only [resize_codeBits fits, output, resize_codeBits (room y)]⟩
  have value : Finds (ext e Y) (O ·.1) (·.2 = ·) := PTime.finds .var fun _ => rfl
  exact (repeated.pull id (PTree.self.node hstart)).trans value
    fun a _ ⟨y, done, code⟩ => ⟨⟨a, y⟩, code, rfl, fun _ same => ⟨y, done, congrArg enc same⟩⟩

/-- A loop that runs until a test succeeds. Each step keeps the invariant and lowers the rank. -/
theorem Finds.until (done : ∀ a, Y a → Prop) (rank : ∀ a, Y a → ℕ) (start : ∀ a, Y a) (bounded : Bounded e Y)
    (test : PDec (ext e Y) fun p => done p.1 p.2) (hstart : PTime e start) (low : PBound e fun a => rank a (start a))
    (invariant : ∀ a, good a (start a))
    (step : ∀ {β : Type} (e' : β → Tree) (a : β → α) (y : ∀ b, Y (a b)), (∀ b, good (a b) (y b)) → (∀ b, ¬done (a b) (y b)) →
      (PTree e' fun b => e (a b)) → PTime e' y →
      Finds e' (fun b => O (a b)) fun b next => good (a b) next ∧ rank (a b) next < rank (a b) (y b)) :
    Finds e O fun a y => good a y ∧ done a y := by
  classical
  refine (Finds.loop bounded (fun a y => if done a y then 0 else rank a y + 1) hstart invariant
    ((low.add (.const 1)).of_le (by grind)) ?_).mono (by grind)
  refine .unless (c := fun p => ¬done p.1.1 p.1.2) (y := (·.1.2)) test.not.restrict PTree.self.snd (by grind) ?_
  refine Finds.mono (good := fun p next => good p.1.1.1 next ∧ rank _ next < rank _ p.1.1.2) ?_ (by grind)
  exact step _ _ _ (·.1.2) (·.2) PTree.self.fst PTree.self.snd

end AnyHardCode.Advice
