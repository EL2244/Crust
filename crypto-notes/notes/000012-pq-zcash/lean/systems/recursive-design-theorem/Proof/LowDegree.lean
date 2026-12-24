import Proof.FieldDegrees
import Proof.InnerInterfaces
import Validator.Validator
set_option linter.deprecated false
namespace ReadStatement
theorem Deg.fold {d s} {f : ℕ → (ℕ → U) → U} (h : ∀ i, Deg d (f i)) (a : Deg d s) : ∀ n : ℕ, Deg d fun x => n.fold (fun i _ u => u ^^^ f i x) (s x)
  | 0 => a
  | n + 1 => .cg (fun _ => Nat.fold_succ ..) ((Deg.fold h a n).xor (h n))
theorem lin_k (a) : Lin (RowChecker.kU a) ∧ Lin (RowChecker.kU · a) := ⟨fun _ _ => eu_inj (by simp only [eu_mul, eu_xor, mul_add]), fun _ _ => eu_inj (by simp only [eu_mul, eu_xor, add_mul])⟩
theorem lowR (pk) (n : InLow pk) : Low (mkR pk) := fun fl i => by
  have two : ∀ {r} c [Decidable c], Deg 2 r → Deg (if c then 100 else 2) r := fun _ _ => .le (by split <;> omega)
  refine ⟨?_, (n i).2.1, fun l q j => ?_⟩ <;> unfold mkR <;> dsimp only <;> split
  · unfold rowsN; split; swap; nofun
    split
    · split; swap; nofun
      exact List.forall_mem_map.2 fun r m => two _ (rowsP_deg (fun _ => .proj _) (fun c => by unfold tabA; split; exacts [.proj _, .const _]) _ r m)
    · rw [codeN, if_neg (c := _ ∧ _) fun m => ‹¬ _› (NodeTexts.lits_id _ m.1).1.2.1]; exact List.forall_mem_map.2 fun r m => .re _ (rowsF_deg ‹_› _ r m)
  · exact fun r m => two _ ((n i).1 r m)
  · unfold codeN; split; swap; exact ⟨.const _, .const _⟩
    have := fun (a b : ℕ → ℕ) c d => Deg.fold (fun i => .bil (lin_k · |>.2) (lin_k · |>.1) (.proj (a i)) (.proj (b i))) (Deg.proj c).succ d
    exact ⟨.fold (fun _ => .map (lin_k _).1 (.proj _)) (.const 0) _, .ite _ (Deg.proj _).succ (.ite _ (this _ _ _ _) (.ite _ (.const _) (this _ _ _ _)))⟩
  · exact (n i).2.2 l q j
#print axioms lowR
end ReadStatement
