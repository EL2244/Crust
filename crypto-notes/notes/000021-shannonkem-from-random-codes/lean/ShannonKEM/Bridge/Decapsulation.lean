import ShannonKEM.Bridge.Encryption
/-!
# The two descriptions decapsulate alike

They have the same public keys, decode the same message, accept the same ciphertexts and derive the
same shared keys.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Classical Sum Params Correctness
open Scheme (Coding)
variable {P : Params} (X : P.Implementation) (H : P.Hash) [Coding]
attribute [local irreducible] Scheme.Parameters.keyVectors Scheme.Parameters.A dotProduct

/-- The recipient uses the decoder of `X`. -/
structure SameDecoder : Prop extends SameCode P where
  take : ∀ T g y fits, Coding.take (dimensions P) T g y fits =
    X.decode (Scheme.streams P.code g) (Scheme.tableLines T) (flat y)

variable {sk : P.SecretKey} {blocks : Fin (dimensions P).keyBlocks → Bits (Fin 1088)}

theorem publicKey_eq (key : (dimensions P).keyVectors blocks = sk.vectors) :
    (general P).publicKey ((general P).matrix H sk.seed) blocks = publicKey H sk ∘ inr := by
  let value (e : Fin P.ℓA → P.SecretVector) (A : Table (Fin P.k) (Fin P.k))
      (p : Fin P.ℓA × Fin P.k) : Bit := e p.1 (inl p.2) + (fun r => A r p.2) ⬝ᵥ (e p.1 ∘ inr)
  have same := congr (congrArg value key) (matrix_eq H sk.seed)
  refine funext fun p : Fin P.ℓA × Fin P.k => ?_
  obtain ⟨i, c⟩ := p
  exact congrFun same (i, c)

theorem decrypt_eq (same : SameDecoder X) (key : (dimensions P).keyVectors blocks = sk.vectors)
    (ct : P.Ciphertext) (fits) :
    (general P).decrypt blocks (rowBlocks H sk.seed) (maskBlocks H (((ct ∘ position) ∘ inl) ∘ inr))
      ((ct ∘ position) ∘ inr) fits = X.decrypt H sk ct := by
  have stripped {n : ℕ} (z : Fin n → Bits (Fin P.k ⊕ Fin P.ℓA)) :
      (dimensions P).strip blocks (fun p => z p.1 p.2) = fun j => strip sk (z j) := congrArg
    (fun (e : Fin P.ℓA → P.SecretVector) j i => z j (inr i) + (z j ∘ inl) ⬝ᵥ (e i ∘ inr)) key
  have table : (dimensions P).decodingTable blocks (rowBlocks H sk.seed) =
      fun s : Fin P.slots => strip sk (row H sk.seed (P.k + s)) :=
    (stripped fun s : Fin P.slots => (dimensions P).slotString (rowBlocks H sk.seed) s).trans
      (funext fun s => congrArg (strip sk) (slotString_eq H sk.seed s.2))
  refine (same.take _ _ _ fits).trans ?_
  exact congr (congr (congrArg X.decode (streams_eq H (tag := tagOf ct) fun _ => rfl))
    (congrArg Scheme.tableLines table)) (congrArg flat (stripped (component ct)))

omit [Coding] in
/-- The re-encryption check of any scheme, from its parts. -/
theorem check_of_parts (G : Transform.Encryption P.m) {seed sk ct w y k}
    (valid : Prop) [Decidable valid] (hw : ∀ fits, Sum.elim ((ct ∘ inl) ∘ inl)
    (G.decrypt sk (G.matrix H seed) (G.masks H ((ct ∘ inl) ∘ inr)) (ct ∘ inr) fits) = w)
    (hy : G.publicKey (G.matrix H seed) sk = y) (hc : G.encryptWith H seed y (G.coins H seed w) w =
    ct ↔ valid) (hk : Transform.first40 (G.coins H seed w 0) = k) : G.decryptAndCheck H seed sk ct =
    (if valid then some k else none).elim (fun _ => 0) fun k o => o.elim 1 k := by
  simp only [Transform.Encryption.decryptAndCheck, hw, hy, hc, hk]
  split <;> rfl

theorem check_eq (same : SameDecoder X) (key : (dimensions P).keyVectors blocks = sk.vectors)
    (ct : P.Ciphertext) :
    (general P).decryptAndCheck H sk.seed blocks (ct ∘ position) =
      (X.recover H sk ct).elim (fun _ => 0) fun k o => o.elim 1 k :=
  check_of_parts H (general P) (w := saltOf ct ⧺ X.decrypt H sk ct) (encrypt H (publicKey H sk)
    (saltOf ct ⧺ X.decrypt H sk ct) = ct) (fun fits => congrArg (Sum.elim (saltOf ct))
    (decrypt_eq X H same key ct fits)) (publicKey_eq H key) ((encrypt_eq H same.toSameCode
    (publicKey H sk) _).congr_left.trans comp_position_inj) (preKey_eq H (publicKey H sk) _)

/-- The two long hashes of `X`. -/
def digestOf : (general P).Digest where
  pkh := X.pkh.eval
  rest x := X.digest.eval (x ∘ inl ⧺ fun p => x (inr (inr (inr (layout p)))))

theorem relabel_eq (pk : P.PublicKey) (ct : P.Ciphertext) :
    (digestOf X).relabel (pk ∘ inl) (pk ∘ inr) (ct ∘ position) = X.relabel pk ct ∘ position := by
  have zero : ∀ a : Bit, a = a + 0 := by decide
  refine (congrArg (fun y => (general P).flip (X.pkh.eval y) (ct ∘ position))
    (Sum.elim_comp_inl_inr pk)).trans ?_
  refine funext fun p : Layout P => ?_
  rcases p with (i | i) | i | i | i
  · exact zero _
  · exact (zero _).trans (congrArg (_ + ·) (ite_eq_left (show i.1 < 1344 by omega)).symm)
  · show (if h : 576 ≤ i.1 then some (⟨i - 576, by omega⟩ : Fin 512) else none).elim
      (ct (position (inr (inl i)))) (ct (position (inr (inl i))) + X.pkh.eval pk ·) = ct (position
      (inr (inl i))) + if 768 + i.1 < 1344 then 0 else bitAt (X.pkh.eval pk) (768 + i.1 - 1344)
    by_cases h : 576 ≤ i.1
    · rw [dite_eq_left h, ite_eq_right (by omega), show 768 + i.1 - 1344 =
        i.1 - 576 by omega, bitAt_of_lt _ (by omega)]
      rfl
    · rw [dite_eq_right h, ite_eq_left (by omega)]
      exact zero _
  · exact zero _
  · exact i.elim0

variable [Transform.KeyLength] (length : P.keyLength = keyBits)

theorem sharedKey_eq (pk : P.PublicKey) (k : Seed) (ct : P.Ciphertext) :
    (general P).sharedKey (digestOf X) H (pk ∘ inl) (pk ∘ inr) k (ct ∘ position) ∘ Fin.cast length =
      X.derive H pk k ct := by
  refine Eq.trans ?_ (congr (congrArg (X.derive H · k) (Sum.elim_comp_inl_inr pk))
    (comp_position_layout ct))
  have start (x : ℕ → Bit) : slice x 0 = fun i : Fin P.m => x i :=
    funext fun _ => congrArg x (Nat.zero_add _)
  funext i
  rw [Implementation.derive, slice, Nat.zero_add, bitAt_of_lt _ (show i.1 < 1088 by omega), start]
  rfl

/-- The positions of the answer to a decapsulation query. -/
def answerPosition : Unit ⊕ Fin P.keyLength → Transform.DecapsAnswer :=
  (fun _ => none) ⧺ fun i => some (Fin.cast length i)

omit [Coding] in
/-- The decapsulation oracle of any scheme, from its parts. -/
theorem oracle_of_parts (G : Transform.Encryption P.m) {dig seed sk z ct y} {barred : Prop}
    (refused : Prop) [Decidable refused] (result : Option Seed) (derive : Seed →
    Bits (Fin P.keyLength)) (hy : G.publicKey (G.matrix H seed) sk = y) (hb : barred ↔ refused)
    (hc : G.decryptAndCheck H seed sk ct = result.elim (fun _ => 0) fun k o => o.elim 1 k)
    (hk : ∀ k, G.sharedKey dig H seed y k ct ∘ Fin.cast length = derive k) : G.decapsOracle dig H
    seed sk z barred ct ∘ answerPosition length = if refused then (0 : Bits Unit) ⧺ derive z else
    (if result.isSome then 1 else 0 : Bits Unit) ⧺ derive (result.getD z) := by
  have eta (k : Seed) : (fun o : Option (Fin 320) => o.elim 1 k) ∘ some = k := rfl
  funext p
  by_cases h : refused <;> cases result <;> cases p <;>
    simp [Transform.Encryption.decapsOracle, Transform.Encryption.decaps, answerPosition, hy, hb,
      hc, h, ← hk, eta]

end ShannonKEM.KEM.Bridge
