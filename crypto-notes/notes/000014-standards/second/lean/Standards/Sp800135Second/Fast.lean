import Standards.Basic.Recompile
import Standards.Sp800135Second

/-! A slice computes each block once. -/
namespace Standards.Sp800135Second

def Blocks.slice.once {α : Type} {h : Nat} [NeZero h] (K : Blocks α h) (a n : Nat) : Result (Vector α n) :=
  let table : Vector (Thunk (Result (Vector α h))) ((a + n) / h + 1) := .ofFn fun i => .mk fun _ => K i
  Vector.ofFnM fun j : Fin n =>
    have : (a + j) / h < (a + n) / h + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    (·[(a + j) % h]'(Nat.mod_lt _ (Nat.pos_of_neZero h))) <$> table[(a + j) / h].get

@[csimp] theorem Blocks.slice.eq_once : @slice = @once := by
  funext α h _ K a n; simp [slice, once, letter, Thunk.get]

recompile IKEv1.cipherKey IKEv1.Ke IKEv2.keys IKEv2.childKeys TLS.PRF TLS.master_secret TLS.extended_master_secret
  TLS.key_block TLS.writeKeys TLS.final_write_key TLS.export_IV TLS.verify_data X963 X942.KEK SSH.KEY SSH.key SRTP.K
  SRTP.sessionKey

end Standards.Sp800135Second
