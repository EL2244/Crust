import Standards.Basic.Lemmas
import Standards.Basic.Recompile
import Standards.Sp800185Second

/-! The blocks of ParallelHash are hashed in one pass over the input. -/
namespace Standards.Sp800185Second

theorem substring_eq (X : Bits) (a b : Nat) : substring X a b = (X.drop a).take (b - a) := by
  unfold substring; split
  next h => rcases h with h | h <;> simp [Nat.sub_eq_zero_of_le, List.drop_of_length_le, h]
  next => split <;> simp; omega

/-- The hash values of the first `n` blocks of `r` bits. -/
def chain {d : Nat} (H : Bits → Vector Bool d) (r : Nat) : Nat → Bits → Bits
  | 0, _ => []
  | n + 1, X => (H (X.take r)).toList ++ chain H r n (X.drop r)

theorem chain_eq {d : Nat} (H : Bits → Vector Bool d) (r n : Nat) (X : Bits) :
    chain H r n X = (List.finRange n).flatMap fun i : Fin n => (H ((X.drop (i * r)).take r)).toList := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp [chain, ih, List.finRange_succ, List.flatMap_map, Nat.succ_mul, Nat.add_comm]

theorem foldl_append {ι : Type} (g : ι → Bits) (l : List ι) (z : Bits) :
    l.foldl (fun z i => z ++ g i) z = z ++ l.flatMap g := by
  induction l generalizing z <;> simp [*]

def Fast.hashBlocks {d : Nat} (H : Bits → Vector Bool d) (X : Bits) (B : Nat) [NeZero B]
    (h : Valid B ∧ Valid (ceilDiv X.length B)) : {n // Valid n} × Bits :=
  (⟨ceilDiv X.length (8 * B), valid_blocks h.2⟩, left_encode B h.1 ++ chain H (B * 8) (ceilDiv X.length (8 * B)) X)

@[csimp] theorem hashBlocks_eq : @hashBlocks = @Fast.hashBlocks := by
  funext d H X B _ h
  have e (i : Nat) : (i + 1) * B * 8 - i * B * 8 = B * 8 := by rw [Nat.succ_mul]; omega
  simp only [hashBlocks, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_append, substring_eq, e]
  simp only [Fast.hashBlocks, chain_eq, Nat.mul_assoc]

recompile ParallelHash128 ParallelHash256 ParallelHashXOF128 ParallelHashXOF256
  A.ParallelHash128 A.ParallelHash256 A.ParallelHashXOF128 A.ParallelHashXOF256

end Standards.Sp800185Second
