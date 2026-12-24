import Proof.ReadPrimitives
/-! The read compression and Keccak are the model's. -/
namespace ReadStatement
open LedgerRules.ChainCircuits
theorem realEq : RealEq := by rw [RealEq, real_F, ← RecursiveGate.cF_eq]; rfl
theorem kecEq : KecEq := fun l h => by
  have f : ∀ g : ℕ → U, (Array.range 25).map g = .ofFn fun i : Fin 25 => g i := fun g => by ext <;> simp
  have e : kec 12 l = (QuadByteHash.Fast.rc.toList.foldl QuadByteHash.Fast.round (.ofFn (n := 25) fun i => if i.1 < 21 then l.getD i.1 0 else 0)).toList := by
    rw [kec, Words.keccakU_eq_fast, Words.Fast.keccakU, if_pos (by decide)]; simp only [Words.Fast.keccakRounds, f]; refine congrArg _ (congrArg₂ (List.foldl · · QuadByteHash.Fast.rc.toList) (funext₂ fun a k => ?_) (congrArg _ (funext fun i => ?_)))
    · have c : ∀ (g : ℕ → U) x, (Array.ofFn fun i : Fin 5 => g i)[x % 5]! = g (x % 5) := fun g x => by simp [Nat.mod_lt]
      simp only [QuadByteHash.Fast.round, c fun x => a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!]; rfl
    · split; rfl; exact List.getD_eq_default _ _ (by omega)
  rw [e, QuadByteHash.p12_eq_fast, QuadByteHash.Fast.p12, ← Array.foldl_toList]; generalize List.foldl _ _ _ = a; simp [w4, toW, getElem!_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp [*] <;> rfl
end ReadStatement
