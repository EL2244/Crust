import QuantumIdealCipher.Definitions.Ciphers

/-! # The Feistel network, round by round -/

namespace QuantumIdealCipher
variable {r : ℕ} {K G : Type} [AddCommGroup G]

theorem feistel_encrypt (F : Fin r × K × G → G) (k : K) (x : G × G) :
    feistel F (false, k, x) = (List.finRange r).foldl (fun x i => (x.2, x.1 + F (i, k, x.2))) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    exact ih (fun z => F (z.1.succ, z.2)) _

theorem feistel_decrypt (F : Fin r × K × G → G) (k : K) (y : G × G) :
    feistel F (true, k, y) = (List.finRange r).foldr (fun i y => (y.2 - F (i, k, y.1), y.1)) y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, ← ih fun z => F (z.1.succ, z.2)]
    rfl

end QuantumIdealCipher
