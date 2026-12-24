import Standards.Rfc8017
import Standards.Rfc8017Second.Lemmas
import Batteries.Tactic.GeneralizeProofs

/-! The two texts of RFC 8017 agree on keys and on the operations. Each theorem has the name of the definitions
that it equates, with the first text on the left. `up` carries a key of the second text to the first. -/
namespace Standards.Rfc8017Second

def PublicKey.up (P : PublicKey) : Rfc8017.PublicKey := ⟨P.n, P.e⟩
def Triplet.up (T : Triplet) : Rfc8017.Triplet := ⟨T.r, T.d, T.t⟩
def Quintuple.up (K : Quintuple) : Rfc8017.SecondForm := ⟨K.p, K.q, K.dP, K.dQ, K.qInv, K.triplets.map (·.up)⟩
def PrivateKey.up : PrivateKey → Rfc8017.PrivateKey
  | first n d => .first n d
  | second K => .second K.up

namespace Agree

theorem PublicKey.onto (P : Rfc8017.PublicKey) : ∃ Q : PublicKey, Q.up = P := ⟨⟨P.n, P.e⟩, rfl⟩

theorem PrivateKey.onto : (K : Rfc8017.PrivateKey) → ∃ L : PrivateKey, L.up = K
  | .first n d => ⟨.first n d, rfl⟩
  | .second ⟨p, q, dP, dQ, qInv, T⟩ => ⟨.second ⟨p, q, dP, dQ, qInv, T.map fun T => ⟨T.r, T.d, T.t⟩⟩, by
    simp [PrivateKey.up, Quintuple.up, Triplet.up, Function.comp_def]⟩

/-! ## 2, 3 -/

theorem Congruent (a b : Int) (n : Nat) : Rfc8017.Congruent a b n ↔ Congruent a b n := .rfl
theorem lambda : Rfc8017.lambda = lambda := rfl
theorem bitLength {n : Nat} (h : n ≠ 0) : Rfc8017.modBits n = bitLength n := (if_no h _ _).symm
theorem octetLength {n : Nat} (h : n ≠ 0) : Rfc8017.k n = octetLength n := by
  rw [Rfc8017.k, bitLength h]; rfl

theorem IsOddPrime (r : Nat) : IsPrime r ∧ r % 2 = 1 ↔ IsOddPrime r := by
  refine ⟨fun ⟨⟨h, hd⟩, _⟩ => ⟨by omega, hd⟩, fun ⟨h, hd⟩ => ⟨⟨by omega, hd⟩, ?_⟩⟩
  have := mt (hd 2 (by omega)) (by omega); omega

theorem Factors (n : Nat) (r : List Nat) : Rfc8017.Factors n r ↔ Factors n r := by
  simp only [Rfc8017.Factors, IsOddPrime, Rfc8017Second.Factors]; grind

theorem PublicKey.Fits (P : PublicKey) (r : List Nat) :
    P.up.Valid r ↔ Rfc8017Second.Factors P.n r ∧ P.Fits r := and_congr_left' (Factors ..)

theorem PublicKey.Valid (P : PublicKey) : (∃ r, P.up.Valid r) ↔ P.Valid := exists_congr (Fits P)

variable (K : Quintuple)

theorem u : K.up.u = K.u := by simp [Quintuple.up]
theorem factors : K.up.factors.map (·.val) = K.factors := by simp [Quintuple.up, Triplet.up, Function.comp_def]
theorem r (i h h') : (K.up.r i h).val = K.r i h' := by
  simp only [Rfc8017.SecondForm.r, Quintuple.r, ← factors, List.getElem_map]
theorem triplet (i h h') : K.up.r i h = (K.triplet i h').r := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  simp [Rfc8017.SecondForm.r, Quintuple.triplet, Quintuple.up, Triplet.up]
theorem d (i h h') : K.up.d i h = (K.triplet i h').d := by
  simp [Rfc8017.SecondForm.d, Quintuple.triplet, Quintuple.up, Triplet.up]
theorem t (i h h') : K.up.t i h = (K.triplet i h').t := by
  simp [Rfc8017.SecondForm.t, Quintuple.triplet, Quintuple.up, Triplet.up]
theorem R (i h h') : K.up.R i h = K.R i h' := by
  simp only [Rfc8017.SecondForm.R, Quintuple.R, toList_first, ← factors, List.map_take]

theorem n : (K : PrivateKey) → K.up.n = K.n
  | .first .. => rfl
  | .second K => congrArg List.prod (factors K)

theorem n_ne_zero : (K : PrivateKey) → K.n ≠ 0
  | .first n _ => NeZero.ne n.val
  | .second K => by
    have (l : List Rfc8017.Positive) : (l.map (·.val)).prod ≠ 0 := by
      induction l with
      | nil => simp
      | cons a l ih => exact Nat.mul_ne_zero (NeZero.ne a.val) ih
    exact n (.second K) ▸ this _

theorem mem_between {a b : Nat} (i) : i ∈ between a b := by
  simp only [between, List.mem_map]
  exact ⟨⟨i.1 - a, by omega⟩, List.mem_finRange _, Subtype.ext (by simp; omega)⟩

theorem cast_pred (x : Positive) : ((x.val - 1 : Nat) : Int) = x.val - 1 := by have := x.2; omega

theorem PrivateKey.Fits (P : PublicKey) (r : List Nat) : (K : PrivateKey) → (K.up.Valid P.up r ↔ K.Fits P r)
  | .first .. => .rfl
  | .second K => by
    simp only [PrivateKey.up, Rfc8017.PrivateKey.Valid, Rfc8017Second.PrivateKey.Fits, Quintuple.Fits, factors,
      Congruent, cast_pred, mem_between, forall_const, Subtype.forall, u]
    refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
      (and_congr_right' (and_congr_right' (forall_congr' fun i => forall_congr' fun h => ?_)))))))
    rw [triplet K i _ h, d K i _ h, t K i _ h, R K i _ h]; rfl

theorem PrivateKey.Valid (K : PrivateKey) (P : PublicKey) : Rfc8017.KeyPair P.up K.up ↔ K.Valid P :=
  exists_congr fun r => by rw [PublicKey.Fits, Fits, and_assoc]

/-! ## 4, 5 -/

theorem I2OSP : @Rfc8017.I2OSP = @I2OSP := rfl
theorem OS2IP : @Rfc8017.OS2IP = @OS2IP := rfl
theorem powMod (x y : Nat) (n : Positive) : Standards.powMod x y n = powMod x y n := rfl

theorem RSAEP (P : PublicKey) (m : Nat) : Rfc8017.RSAEP P.up m = RSAEP P m :=
  ite_congr (by have := P.n.2; simp [PublicKey.up]; omega) (fun _ => rfl) fun _ => rfl
theorem RSAVP1 (P : PublicKey) (s : Nat) : Rfc8017.RSAVP1 P.up s = RSAVP1 P s := RSAEP P s

theorem foldl_between {α : Type} {a b b' : Nat} (e : b = b') {f : α → _ → α} {g : α → _ → α}
    (h : ∀ s i hi hi', f s ⟨i, hi⟩ = g s ⟨i, hi'⟩) (s : α) : (between a b).foldl f s = (between a b').foldl g s := by
  subst e; rw [show f = g from funext fun s => funext fun i => h s i _ _]

theorem RSADP (K : PrivateKey) (c : Nat) : Rfc8017.RSADP K.up c = RSADP K c := by
  have := n_ne_zero K
  unfold Rfc8017.RSADP Rfc8017Second.RSADP
  rw [n]
  refine ite_congr (by simp; omega) (fun _ => rfl) fun _ => ?_
  cases K with
  | first => rfl
  | second K =>
    simp only [PrivateKey.up, List.forIn_pure_yield_eq_foldl, Id.run_pure, bind_pure_comp, map_pure]
    rw [r K 1 _ (by bound), foldl_between (u K)]
    · rfl
    · intro s i hi hi'
      simp only [val_mod, r K (i - 1) _ (by bound), triplet K i _ hi', d K i _ hi', t K i _ hi']; rfl

theorem RSASP1 (K : PrivateKey) (m : Nat) : Rfc8017.RSASP1 K.up m = RSASP1 K m := RSADP K m

/-! ## B.2.1, 7, 8.1, 9.1 -/

theorem MGF1.T (Hash : Hash) (Z : Bytes) (h) (n : Nat) (hn : n ≤ 2 ^ 32) :
    (Rfc8017.MGF1.T Hash Z h n).map (·.toList) = some (Vector.flatten <| .ofFn fun counter : Fin n =>
      Hash (Z ++ (Rfc8017Second.I2OSP counter 4).get (by simp [Rfc8017Second.I2OSP]; omega)) (by bound)).toList := by
  induction n with
  | zero => simp [Rfc8017.MGF1.T]
  | succ n ih =>
    obtain ⟨T, hT, e⟩ := Option.map_eq_some_iff.1 (ih (by omega))
    have : (Rfc8017Second.I2OSP n 4).isSome := by simp [Rfc8017Second.I2OSP]; omega
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 this
    rw [Rfc8017.MGF1.T, hT, I2OSP]
    simp [hC, e, Vector.ofFn_succ, Vector.flatten_push, Vector.toList_cast]

theorem MGF1 (Hash : Hash) : Rfc8017.MGF1 Hash = MGF1 Hash := by
  funext Z n
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  unfold Rfc8017.MGF1 Rfc8017Second.MGF1
  by_cases h1 : n > 2 ^ 32 * Hash.L
  · simp [h1]
  by_cases h2 : Z.length + 4 < Hash.max
  · obtain ⟨T, hT, e⟩ := Option.map_eq_some_iff.1 (MGF1.T Hash Z h2 _ (ceilDiv_le (Nat.le_of_not_lt h1)))
    simp only [h1, h2, hT, Nat.not_le.2 h2, or_self, not_true, ite_false, dite_false, bind, pure,
      Option.bind_some, e]
  · simp [h2, Nat.not_lt.1 h2]

theorem octets (n : Nat) (X : Bytes) (h) : Rfc8017.octets n X h = first n X (Nat.le_of_eq h.symm) := by
  subst h; simp [Rfc8017.octets, first]

theorem octets_eq {n X h} (v : Vector Byte n) (e : X = v.toList) : Rfc8017.octets n X h = v := by
  subst e; rfl

theorem RSAES_OAEP_DECRYPT (Hash MGF) (K : PrivateKey) (C L : Bytes) :
    Rfc8017.RSAES_OAEP_DECRYPT Hash MGF K.up C L = RSAES_OAEP_DECRYPT Hash MGF K C L := by
  unfold Rfc8017.RSAES_OAEP_DECRYPT Rfc8017Second.RSAES_OAEP_DECRYPT
  dsimp only; generalize_proofs; generalize hk : Rfc8017.k K.up.n = k at *
  obtain rfl : k = _ := by rw [← hk, n, octetLength (n_ne_zero K)]
  simp only [RSADP, Nat.not_lt, octets]
  rfl

theorem RSAES_PKCS1_V1_5_DECRYPT (K : PrivateKey) (C : Bytes) :
    Rfc8017.RSAES_PKCS1_V1_5_DECRYPT K.up C = RSAES_PKCS1_V1_5_DECRYPT K C := by
  unfold Rfc8017.RSAES_PKCS1_V1_5_DECRYPT Rfc8017Second.RSAES_PKCS1_V1_5_DECRYPT
  dsimp only; generalize_proofs; generalize hk : Rfc8017.k K.up.n = k at *
  obtain rfl : k = _ := by rw [← hk, n, octetLength (n_ne_zero K)]
  simp only [RSADP, I2OSP, OS2IP]
  split
  · rfl
  refine bind_congr fun m => bind_congr fun ⟨⟨EM⟩, h⟩ => ?_
  match EM with
  | [] | [_] => simp at h; omega
  | a :: b :: rest =>
    by_cases ha : a = 0 <;> by_cases hb : b = 2 <;> simp [ha, hb] <;> grind

theorem EMSA_PSS_ENCODE (Hash MGF sLen M emBits salt h) :
    Rfc8017.EMSA_PSS_ENCODE Hash MGF sLen M emBits salt h = EMSA_PSS_ENCODE Hash MGF sLen M emBits salt := by
  unfold Rfc8017.EMSA_PSS_ENCODE Rfc8017Second.EMSA_PSS_ENCODE
  simp only [Nat.not_lt, ge_iff_le, Nat.not_le.2 h, or_false]
  refine dite_congr rfl (fun _ => rfl) fun hM => dite_congr rfl (fun _ => rfl) fun _ => bind_congr fun salt => ?_
  have e (mHash : Vector Byte Hash.L) (h) : Rfc8017.octets (8 + Hash.L + sLen) ([0, 0, 0, 0, 0, 0, 0, 0] ++ mHash.toList ++ salt.toList) h =
      Vector.replicate 8 (0 : Byte) ++ mHash ++ salt := octets_eq _ (by
    simp only [Vector.toList_append, Vector.toList_replicate]; rfl)
  simp only [e]
  refine bind_congr fun dbMask => congrArg some (octets_eq _ ?_)
  rw [octets_eq ((Vector.replicate (ceilDiv emBits 8 - sLen - Hash.L - 2) (0 : Byte) ++ #v[(1 : Byte)] ++ salt).cast (by omega)) 
    (by simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate]; rfl)]
  simp only [Vector.toList_cast, Vector.toList_append]; rfl

/-- Outside the precondition of the first text, the second refuses. -/
theorem EMSA_PSS_ENCODE_none (Hash : Hash) (MGF sLen M emBits salt) (h : ¬8 + Hash.L + sLen < Hash.max) :
    Rfc8017Second.EMSA_PSS_ENCODE Hash MGF sLen M emBits salt = none := by
  simp [Rfc8017Second.EMSA_PSS_ENCODE, Nat.not_lt.1 h]

theorem RSASSA_PSS_SIGN (Hash MGF sLen) (K : PrivateKey) (M salt h) :
    (Rfc8017.RSASSA_PSS_SIGN Hash MGF sLen K.up M salt h).map (·.toList) =
      (RSASSA_PSS_SIGN Hash MGF sLen K M salt).map (·.toList) := by
  unfold Rfc8017.RSASSA_PSS_SIGN Rfc8017Second.RSASSA_PSS_SIGN
  rw [n, octetLength (n_ne_zero K), bitLength (n_ne_zero K)]
  simp only [RSASP1, EMSA_PSS_ENCODE]
  rfl

end Agree
end Standards.Rfc8017Second
