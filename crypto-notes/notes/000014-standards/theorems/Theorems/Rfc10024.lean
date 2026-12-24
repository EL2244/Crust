import Standards.Rfc10024.Kernel
import Standards.Rfc10024.Lemmas
import Theorems.Fips203
import Theorems.Rfc9846

/-! Both sides finish, and they have the same secret unless ML-KEM has a decapsulation failure. -/
namespace Standards.Rfc10024
open Fips203 Rfc9846

theorem HybridGroup.agree (G : HybridGroup) {d z ek dk a b} (m)
    (keys : ML_KEM.KeyGen (P := G.MLKEM) (some d) (some z) = some (some (ek, dk)))
    (ecdhe : G.ECDHE.Agree a b ∧ G.ECDHE.Completes a b) :
    ∃ he hd K c K' secret secret', ML_KEM.Encaps (P := G.MLKEM) ek (some m) he = some (some (K, c)) ∧
      ML_KEM.Decaps (P := G.MLKEM) dk c hd = some K' ∧
      G.server b (G.clientShare ek a) (some m) = some (some (G.serverShare c b, secret)) ∧
      G.client dk a (G.serverShare c b) hd = some (some secret') ∧ (secret = secret' ↔ K = K') := by
  obtain ⟨h, encaps, decaps⟩ := never_fails (P := G.MLKEM) keys
  obtain ⟨⟨K, c⟩, encaps⟩ := encaps m
  obtain ⟨K', decaps⟩ := decaps c
  obtain ⟨Z, e⟩ := Option.ne_none_iff_exists'.1 ecdhe.2
  exact ⟨h.1, h.2, K, c, K', _, _, encaps, decaps, G.server_clientShare encaps (ecdhe.1.symm.trans e),
    G.client_serverShare decaps e, by simp [G.sharedSecret_inj]⟩

/-- A run in which they have the same secret. -/
theorem witness (a b) : let G := X25519MLKEM768
    ∃ d z m ek dk h share secret, ML_KEM.KeyGen (P := G.MLKEM) (some d) (some z) = some (some (ek, dk)) ∧
      G.server b (G.clientShare ek a) (some m) = some (some (share, secret)) ∧
      G.client dk a share h = some (some secret) := by
  intro G
  let _ := ML_KEM_768
  obtain ⟨d, z, m, _, _, _, ek, dk, _, Â, keys, -, -, -, hA, small⟩ : ∃ d z m K he hc, Kernel.Known d z m K he hc :=
    ⟨_, _, _, _, _, _, mlkem768⟩
  replace keys : ML_KEM.KeyGen (some d) (some z) = some (some (ek, dk)) := by simp [ML_KEM.KeyGen, keys]
  obtain ⟨_, hd, _, _, _, secret, _, encaps, decaps, server, client, same⟩ := G.agree m keys (x25519_agree a b)
  have abs (e : Z q) (h : e.val < 832 ∨ q - 832 < e.val) : |(Fips203.residue e).valMinAbs| < round (q / 4) := by
    rw [show round (q / 4) = 832 by decide +kernel, Fips203.residue, ZMod.valMinAbs_def_pos, ZMod.val_cast_of_lt e.isLt, abs_lt]
    have := e.isLt
    simp only [q] at *; split <;> omega
  obtain rfl := same.2 (correctness keys encaps decaps hA fun i => abs _ (entry_eq _ _ i.isLt ▸ small i i.isLt)).symm
  exact ⟨d, z, m, ek, dk, hd, _, _, keys, server, client⟩

end Standards.Rfc10024
