import Standards.Sp800108Second.Lemmas
import Standards.Sp80056cSecond

/-! Byte strings, and the results of several expansions. -/
namespace Standards.Sp80056cSecond

theorem bits_eq (X : Bytes) : bits X = bitsOfBytesMsb X := by
  refine List.ext_getElem (by simp [bits]) fun i _ _ => ?_
  simp [bits, getElem_bitsOfBytesMsb, BitVec.testBit_toNat, ← BitVec.getLsbD_eq_getElem]

theorem all_eq_ok {m : Nat} {β : Fin m → Type} (f : (i : Fin m) → Except Error (β i)) (x) :
    all f = .ok x ↔ ∀ i, f i = .ok (x i) := by
  induction m with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => congrArg Except.ok (funext fun i : Fin 0 => i.elim0)⟩
  | succ m ih =>
    rw [all, Fin.forall_fin_succ, ← ih (fun i => f i.succ) fun i => x i.succ]
    cases f 0 <;> cases all (fun i : Fin m => f i.succ) <;> simp [Except.bind, Except.map]
    exact ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨a, b⟩ => funext fun i => by subst a b; exact i.cases rfl fun _ => rfl⟩

end Standards.Sp80056cSecond
