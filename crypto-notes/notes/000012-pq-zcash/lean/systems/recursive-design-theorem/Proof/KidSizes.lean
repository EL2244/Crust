import Proof.NodeInterfaces
import Proof.FileTests
/-! Sizes of kids and rows of outer kinds. -/
namespace ReadStatement
open List NodeTexts RecursiveVerifier.NodeText
theorem len_fm {α β} {l : List α} {f : α → List β} {a b} (h : l.length ≤ a) (k : ∀ x ∈ l, (f x).length ≤ b) : (l.flatMap f).length ≤ a * b := by
  rw [length_flatMap]; exact (sum_le_length_nsmul _ _ (forall_mem_map.2 k)).trans (by rw [length_map]; exact Nat.mul_le_mul_right _ h)
attribute [local irreducible] txt NodeTexts.ok NodeTexts.ad Fl.rg in
theorem shortListsN : ShortListsN := fun F A i v => by
  refine and_assoc.1 ⟨?_, fun j => ?_⟩
  · unfold kidsN; dsimp only; split; simp
    next h =>
    have a := len_fm (a := 32) (b := 1536) (l := (txt lits F i).1.2) (f := fun k => blk k.j k.y) (by omega) fun _ _ => by simp [NodeTexts.blk]
    simp only [length_cons, flatten_cons, length_append, length_map, len_R, length_flatten, map_map, Function.comp_def, length_flatMap, show ∀ a b c d e f g, (Item.head a b c d e f g).length = 16 from fun _ _ _ _ _ _ _ => rfl, map_const', sum_replicate, smul_eq_mul] at a ⊢
    have := Nat.mul_le_mul (show (txt lits F i).1.2.length ≤ 32 by omega) (show 16 + (txt lits F i).2.nv ≤ 16 + 2 ^ 24 by omega); omega
  unfold rowsN; split_ifs with h _ m <;> try exact Nat.zero_le _
  · have e := Nat.pow_le_pow_right two_pos ((ok_id h 0 .empty m).1.2.2.2.1.trans_le (lits_id _ m).1.2.2.2.2.2.1)
    simp only [rowsP, length_map, length_append, len_R, length_flatMap, length_cons, length_nil, map_const', sum_replicate, length_range, smul_eq_mul, pow_add]; omega
  · have k : ∀ i, let p := CompiledCircuits.DerivationTables.kids (S := shpR) i; p.length ≤ 32 ∧ ∀ x ∈ p, x.length ≤ 8 := fun i => by unfold CompiledCircuits.DerivationTables.kids; split <;> decide
    rw [length_map]; exact (len_fm (length_zipIdx.trans_le (k _).1) fun p u => len_fm ((k _).2 _ (fst_mem_of_mem_zipIdx u)) fun _ _ => (len_R ..).le).trans (by decide)
end ReadStatement
