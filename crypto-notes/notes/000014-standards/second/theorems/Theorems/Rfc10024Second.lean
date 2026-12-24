import Standards.Basic.Lemmas
import Standards.Rfc10024Second
import Theorems.Rfc9846Second

/-! # RFC 10024, second text: the parts of a concatenation, the sizes, and the agreement of both sides -/
namespace Standards.Rfc10024Second
open Fips203 Rfc9846Second
variable (G : Hybrid) {a b : ℕ}

theorem Hybrid.join_eq (kem : Vector Byte a) (ecdhe : Vector Byte b) :
    (G.join kem ecdhe).toList = if G.kemFirst then kem.toList ++ ecdhe.toList else ecdhe.toList ++ kem.toList := by
  cases h : G.kemFirst <;> exact List.ext_getElem (by simp [add_comm]) fun i _ _ => by simp [join, h, List.getElem_append]

theorem Hybrid.parts_eq_some {X kem ecdhe} : G.parts a b X = some (kem, ecdhe) ↔ X = (G.join kem ecdhe).toList := by
  have parts (kem : Vector Byte a) (ecdhe : Vector Byte b) : G.parts a b (G.join kem ecdhe) = some (kem, ecdhe) := by
    cases h : G.kemFirst <;> simp [Hybrid.parts, join, h]
  refine ⟨fun e => ?_, by rintro rfl; exact parts ..⟩
  unfold Hybrid.parts at e
  split at e <;> cases e
  refine List.ext_getElem (by simpa) fun i _ _ => ?_
  by_cases h : G.kemFirst <;> simp [join, h] <;> intros <;> congr 1 <;> omega

/-- The client's share, the server's share and the shared secret. -/
theorem sizes : [X25519MLKEM768, SecP256r1MLKEM768, SecP384r1MLKEM1024].map (fun G =>
    (G.keyLength + G.ecdhe.shareLength, G.ciphertextLength + G.ecdhe.shareLength, 32 + G.ecdhe.secretLength)) =
    [(1216, 1120, 64), (1249, 1153, 64), (1665, 1665, 80)] := rfl

/-- The client computes the secret of the server if each of the two parts gives both sides the same value. -/
theorem Hybrid.finish_answer {ek x y X Y m share secret} {dk : 𝔹 _}
    (checked : DecapsulationKeyCheck (P := G.kem) dk = some dk)
    (e : G.answer (G.join ek X) (some m) y = some (.ok (share, secret)))
    (kem : ∀ K c, ML_KEM.Encaps_internal (P := G.kem) ek m = some (K, c) →
      ML_KEM.Decaps_internal (P := G.kem) dk c = some K)
    (hY : G.ecdhe.share y = some Y) (ecdhe : G.ecdhe.agree x Y = G.ecdhe.agree y X) :
    G.finish dk x share = some (.ok secret) := by
  simp only [answer, G.parts_eq_some.2 rfl, Option.bind_eq_bind, Option.bind_some, ML_KEM.Encaps, hY] at e
  cases hZ : G.ecdhe.agree y X <;> simp only [hZ, Option.bind_some, Option.bind_none] at e
  · cases e
  split at e
  · cases e
  rename_i h
  obtain ⟨-, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 h
  cases hK : ML_KEM.Encaps_internal (P := G.kem) ek m <;> simp only [hK] at e <;> cases e
  simp [finish, G.parts_eq_some.2 rfl, checked, ecdhe, hZ, ML_KEM.Decaps, kem _ _ hK, pure, Except.pure]

end Standards.Rfc10024Second
