import NextBlock.Proofs.CloserThaws
import NextBlock.Proofs.HostPayment
import NextBlock.Proofs.LedgerAnyChain
import NextBlock.Proofs.QuietBlock
import NextBlock.Proofs.ColumnPaths
import NextBlock.Proofs.WideListSeal
/-! Thaws, Sweeps: the theorems. -/
namespace ByteValidator
theorem shutS : ShutS := fun _ _ _ _ rs g c y n t h => (shut_ends back_ends' (ts := [rs]) c y n ⟨by simp, List.forall_mem_singleton.2 t⟩ (fun j m =>
  let ⟨a, b, _, _, d, e⟩ := h j m; ⟨List.mem_singleton.2 a, d.1.2.1, b, _, _, d.laid e, rfl⟩) g).mono fun _ _ _ => .imp_right fun ⟨_, _, x⟩ => ⟨seal_len c (x _ (.refl _)), _, x _ (.refl _)⟩
theorem thaws : Thaws theN theH := thaws_of ledAny quietAny pay_sure shutS
theorem sweeps : Sweeps := fun c ch a o z own e fa t s1 s3 s4 fo ak lv ow sn f2 op => by
  have t16 := fa.1; have := (sn.2.2 _ (LedgerBytes.br_mem ch.len)).1; have := sn.1
  have C : (2 * a.t + 1) / 2 = a.t := by omega
  have B : 11 + 129 * (2 * a.t) + 32 * a.t + 420 * ((a.t + 7) / 8) + 180 * max a.t (min a.t (c.br ch.len).rs) ≤ 851 + 470 * a.t := by omega
  refine ⟨⟨a, [(o, a.bl)], [], own, .replicate (2 * a.t) [], _, ch.len, z.map (·.1), 0, fun _ _ => wdOf 32 []⟩, rfl, rfl, fun u v =>
    ⟨⟨fa, t, by simpa using s1, by simpa using s1, s3, by simpa only [List.zip_map', List.map_id'] using s4⟩, ⟨by simp, List.forall_mem_singleton.2 ⟨fo, fa.2.2.1, ak, lv, u⟩⟩,
    ⟨ow, nofun, fun p m => by rw [List.eq_of_mem_replicate m]; decide, by positivity, by simpa using f2, by simpa using fo.2.2.2.2.2, by simpa using v⟩, ?_,
    le_rfl, by dsimp only; omega, op.2.1, op.2.2, op.1⟩⟩
  simp only [List.length_replicate, C, List.length_singleton, List.length_nil, List.flatten_replicate_nil, add_zero]
  exact ⟨trivial, by omega, by omega, le_rfl, by omega, by omega, Nat.mul_le_mul_left _ B⟩
end ByteValidator
#print axioms ByteValidator.thaws
#print axioms ByteValidator.sweeps
