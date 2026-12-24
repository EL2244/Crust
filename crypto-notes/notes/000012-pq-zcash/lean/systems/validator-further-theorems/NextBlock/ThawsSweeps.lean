import NextBlock.CloserTakes
import NextBlock.Proofs.HostPayment
import NextBlock.Proofs.LedgerAnyChain
import NextBlock.Proofs.ColumnPaths
import NextBlock.Proofs.CloserCloses
/-! The theorems thaws and takesBy. For the extended validator, later-records replaces this module with one that proves thaws and sweeps. -/
namespace ByteValidator
theorem shutS : ShutS := fun _ _ _ _ rs g c y n t h => (shut_ends back_ends' (ts := [rs]) c y n ⟨by simp, List.forall_mem_singleton.2 t⟩ (fun j m =>
  let ⟨a, b, _, _, d, e⟩ := h j m; ⟨List.mem_singleton.2 a, d.1.2.1, b, _, _, d.laid e, rfl⟩) g).mono fun _ _ _ => .imp_right (.imp_right (.imp fun _ x => x _ (.refl _)))
theorem thaws : Thaws theZ theH := thaws_of ledAny quietAny pay_sure shutS
theorem takesBy : TakesBy theZ (fun f => (Raws.of f).load.k0.coversBoth) closeZ := takesBy_of shutS
end ByteValidator
#print axioms ByteValidator.thaws
#print axioms ByteValidator.takesBy
