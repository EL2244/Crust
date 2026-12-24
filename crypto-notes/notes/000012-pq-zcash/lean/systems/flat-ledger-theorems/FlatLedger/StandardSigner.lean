import FlatLedger.RealWidthFormats
/-! With messages read as bytes, the ledger's signature test is slh_verify of FIPS 205 under the context pid. -/
namespace FlatLedger.Gate.OneCallLayout
open Standards Standards.Fips205
/-- The 65 bytes of a signed message. -/
def msgBytes (m : List F) : Bytes := pack 65 (lane m)
/-- A field of k bytes, in which bit i of byte j is bit 8 j + i. -/
def fieldBytes (k : ℕ) (x : Bv (8 * k)) : Bytes := pack k fun i => ex x (swap i)
theorem msg_bytes (pid m) : msgBytes (msg pid m) = toByte 0 1 ++ toByte 31 1 ++ fieldBytes 31 pid ++ fieldBytes 32 m := by
  have f (k) (x : Bv (8 * k)) : List.ofFn (msb (8 * k) 0 (ex x)) = bitsBE (fieldBytes k x) :=
    List.ext_getElem (by simp [fieldBytes]) fun i hi hi' => by
      have := congrFun (lane_bitsBE (fieldBytes k x)) i
      rw [lane, List.getD_eq_getElem _ _ hi'] at this
      rw [List.getElem_ofFn, msb, zero_add, this]; exact (ofBytes_pack (l := fun i => ex x (swap i)) (by simpa using hi)).symm
  rw [msgBytes, msg, f 31, f 32, nb_bytes 1, nb_bytes 1, ← bitsBE_append, ← bitsBE_append, ← bitsBE_append, lane_bitsBE]
  generalize hX : (toByte 0 1).toList ++ (toByte 31 1).toList ++ fieldBytes 31 pid ++ fieldBytes 32 m = X
  have len : X.length = 65 := by simp [← hX, fieldBytes]
  exact (congrArg Vector.toList (pack_eq (X := ⟨X.toArray, len⟩) fun _ _ => rfl)).trans (by simp [← hX])
theorem verify_standard (S : Slh (Bv 128) (List F)) (h : S.bytes = msgBytes) (s root pid m σ fit) :
    S.Verify s root (msg pid m) σ ↔ @slh_verify S.set (fieldBytes 32 m) ((List.range 1068).flatMap fun j => S.word (σ j))
      (fieldBytes 31 pid) (@PublicKey.mk S.set (S.word s) (S.word root)) fit := by
  have l : (fieldBytes 31 pid).length = 31 := by simp [fieldBytes]
  have e : S.bytes (msg pid m) = toByte 0 1 ++ toByte (fieldBytes 31 pid).length 1 ++ fieldBytes 31 pid ++ fieldBytes 32 m := by
    rw [h, l, msg_bytes]
  have k {X Y} (e : X = Y) (g pk a b) : @slh_verify_internal S.set X g pk a = @slh_verify_internal S.set Y g pk b := by
    subst e; rfl
  unfold slh_verify
  rw [if_neg (by omega)]
  exact iff_of_eq (congrArg (· = true) (k e ..))
/-- The two sets of the standard, as values of Side.S. -/
def shakeSigner : Slh (Bv 128) (List F) := slhShake word128 msgBytes
def shaSigner : Slh (Bv 128) (List F) := ShaRows.slhSha word128 msgBytes fun _ => by simp [msgBytes]
end FlatLedger.Gate.OneCallLayout
