import Agree.Curve
import Agree.Rfc2104
import Standards.Sp800186
import Theorems.Rfc6979.Conversions
import VerifiedGarbage.Spec.Ecdsa.Rfc6979
import VerifiedGarbage.Spec.P192
import VerifiedGarbage.Spec.P224
import VerifiedGarbage.Spec.P256
import VerifiedGarbage.Spec.P384
import VerifiedGarbage.Spec.P521

/-! RFC 6979, for ECDSA over prime fields. The outside loop of step h stops after a given number of candidates. -/
namespace Agree.Rfc6979
open Standards Standards.Rfc6979 Standards.Sp800186
open Standards.Rfc2104 (HMAC)
open VG hiding Byte
open Agree.Rfc2104 (Same hmac)
variable (C : Spec.Weierstrass.Curve)

/-- Their curve as key parameters. -/
def ecdsa : ECDSA (GF C.p) C.n := .prime (Curve.curve C) C.n (.ofNat _ C.gx, .ofNat _ C.gy)

set_option exponentiation.threshold 521 in
/-- Their five NIST curves are those of SP 800-186. -/
theorem curves : ecdsa Spec.P192.curve = .ofDomain P192 ∧ ecdsa Spec.P224.curve = .ofDomain P224 ∧
    ecdsa Spec.P256.curve = .ofDomain P256 ∧ ecdsa Spec.P384.curve = .ofDomain P384 ∧
    ecdsa Spec.P521.curve = .ofDomain P521 := by
  have same (C : Spec.Weierstrass.Curve) (D : Domain (.prime C.p)) (hn : C.n = D.n)
      (h : (GF.ofNat _ C.a, GF.ofNat _ C.b, GF.ofNat _ C.gx, GF.ofNat _ C.gy) = (D.a, D.b, D.G)) :
      ecdsa C = hn ▸ .ofDomain D := by
    obtain ⟨⟨a, b⟩, G, n, _⟩ := D
    cases hn; cases h; rfl
  exact ⟨same Spec.P192.curve P192 rfl (by decide +kernel), same Spec.P224.curve P224 rfl (by decide +kernel),
    same Spec.P256.curve P256 rfl (by decide +kernel), same Spec.P384.curve P384 rfl (by decide +kernel),
    same Spec.P521.curve P521 rfl (by decide +kernel)⟩

/-! ## Conversions -/

theorem nBits : Spec.Ecdsa.nBits C = qlen C.n := (if_no (NeZero.ne _) ..).symm

theorem rlen : Spec.Ecdsa.Rfc6979.rlen C = rolen C.n := by rw [Spec.Ecdsa.Rfc6979.rlen, nBits]; rfl

/-- All strings of whole bytes. -/
theorem bits2int_eq (b : Bytes) : Spec.Ecdsa.Rfc6979.bits2int C b = bits2int C.n (bitsOfBytesMsb b) := by
  rw [(bits2int_eq_div ..).2, natOfBitsMsb_bitsOfBytesMsb, length_bitsOfBytesMsb, Spec.Ecdsa.Rfc6979.bits2int,
    Spec.Ecdsa.hashToInt, nBits, Curve.ofBytes]
  split
  · rw [Nat.sub_eq_zero_of_le ‹_›]; rfl
  · rfl

/-- All `x < q`. -/
theorem int2octets_eq {x : ℕ} (h : x < C.n) : Spec.Ecdsa.Rfc6979.int2octets C x = (int2octets C.n x).toList := by
  rw [Spec.Ecdsa.Rfc6979.int2octets, rlen, Curve.toBytes, int2octets, BitVec.ofNatLT_eq_ofNat]

/-- All strings of whole bytes. -/
theorem bits2octets_eq (b : Bytes) :
    Spec.Ecdsa.Rfc6979.bits2octets C b = (bits2octets C.n (bitsOfBytesMsb b)).toList := by
  rw [Spec.Ecdsa.Rfc6979.bits2octets, bits2int_eq, int2octets_eq C (Nat.mod_lt _ (NeZero.pos _))]; rfl

/-! ## The signature for a given `k` -/

def values {q : ℕ} (σ : GF q × GF q) : ℕ × ℕ := (σ.1.val, σ.2.val)

/-- All `x` and `k` in range, and all hash values. Theirs has no value where `k` is not suitable. -/
theorem signWith (x k : Range C.n) (h1 : Bits) : Spec.Ecdsa.signWith C x (bits2int C.n h1) k =
    if suitable (ecdsa C).r x h1 k then some (values (pair (ecdsa C).r x h1 k)) else none := by
  have := x.2; have := k.2
  have e : Curve.point (Spec.Weierstrass.mul k (Spec.Weierstrass.G C)) = (ecdsa C).mul k := Curve.mul ..
  simp only [Spec.Ecdsa.signWith, suitable, pair, ECDSA.r, ← e]
  rw [if_yes (by omega)]
  cases Spec.Weierstrass.mul .. with
  | infinity => simp [Curve.point]
  | affine X Y =>
    have s (a b c d : Fin C.n) : a * (b + c * d) = (b + d * c) * a := by grind
    have r : Fin.ofNat C.n (X.val % C.n) = GF.ofNat C.n X.val := GF.ext (Nat.mod_mod ..)
    have z : X.val % C.n = 0 ↔ GF.ofNat C.n X.val = 0 :=
      ⟨fun h => GF.ext (h.trans (Nat.zero_mod _).symm), fun h => (congrArg GF.val h).trans (Nat.zero_mod _)⟩
    simp only [s]
    simp only [r, z, Curve.pow (m := C.n) (Fin.ofNat ..), decide_eq_true_eq, ne_eq, ← not_or, ite_not]
    rfl

/-- Theirs also takes values of `k` out of range, and refuses them. -/
theorem signWith_range (x e : ℕ) {k : ℕ} (h : ¬(1 ≤ k ∧ k ≤ C.n - 1)) : Spec.Ecdsa.signWith C x e k = none :=
  if_no (by omega) ..

/-! ## The generation of `k`, for all hash functions that agree -/

variable {G H} (same : Same G H)
include same

/-- Steps b to g. -/
theorem init (x : Range C.n) (h1 : Bytes) (h : H.B + H.L + 1 + 2 * rolen C.n < H.max) :
    let s := seed H (int2octets C.n x ++ bits2octets C.n (bitsOfBytesMsb h1))
    Spec.Ecdsa.Rfc6979.init C G H.L x h1 = (s.1.toList, s.2.toList) := by
  have := x.2
  simp only [Spec.Ecdsa.Rfc6979.init, int2octets_eq C (x := x) (by omega), bits2octets_eq, seed, Id.run_pure,
    ← hmac same, Vector.toList_replicate, List.append_assoc, List.singleton_append]

/-- Step h.2, with the number of steps that `blocks` shows to be ours. -/
theorem genT (K V : Vector Byte H.L) (n : ℕ) :
    Spec.Ecdsa.Rfc6979.genT G K.toList n V.toList = ((draw H K n V).2, (draw H K n V).1.toList) := by
  have := H.sizes
  induction n generalizing V with
  | zero => rfl
  | succ n ih => rw [Spec.Ecdsa.Rfc6979.genT, hmac same _ _ (by bound), ih]; rfl

omit same in
theorem blocks (K V : Vector Byte H.L) : let d := draw H K (Spec.Ecdsa.Rfc6979.blocks C H.L) V
    fill H (qlen C.n) K V [] = (d.1, bitsOfBytesMsb d.2) := by
  have : NeZero (8 * H.L) := ⟨by have := H.sizes; omega⟩
  have e : Spec.Ecdsa.Rfc6979.blocks C H.L = ceilDiv (qlen C.n) (8 * H.L) := by
    rw [Spec.Ecdsa.Rfc6979.blocks, nBits, Nat.add_sub_assoc (Nat.pos_of_neZero _)]; rfl
  exact fill_eq H _ _ K V [] (by simpa [e] using le_ceilDiv_mul ..) fun m hm => by
    simpa using fun h => Nat.not_le_of_lt (e ▸ hm) (ceilDiv_le h)

variable (x : Range C.n) (h1 : Bits) (h : H.B + H.L + 1 < H.max)

/-- Their loop from a state of ours. -/
private def loop (s : State H) (tries : ℕ) :=
  Spec.Ecdsa.Rfc6979.search C G H.L x (bits2int C.n h1) s.1.toList s.2.toList tries

private theorem step (s : State H) (tries : ℕ) : loop C x h1 (G := G) s (tries + 1) =
    if a : Accepts (suitable (ecdsa C).r x h1) (candidate H C.n s) then
      (some (values (pair (ecdsa C).r x h1 ⟨_, a.1⟩)), 1)
    else (loop C x h1 (G := G) (later H C.n h s 1) tries).map id (· + 1) := by
  generalize e : candidate H C.n s = k
  simp only [candidate, blocks] at e
  simp only [loop, Spec.Ecdsa.Rfc6979.search, genT same, bits2int_eq, e, later, blocks, Spec.Ecdsa.Rfc6979.next,
    ← hmac same]
  by_cases r : 1 ≤ k ∧ k ≤ C.n - 1
  · rw [signWith C x ⟨k, r⟩]
    by_cases a : suitable (ecdsa C).r x h1 ⟨k, r⟩
    · rw [if_yes a, dif_yes ⟨r, a⟩]
    · rw [if_no a, dif_no fun a' => a a'.2]; rfl
  · rw [signWith_range C _ _ r, dif_no fun a => r a.1]; rfl

private theorem refuses (n : ℕ) (s : State H)
    (no : ∀ j < n, ¬Accepts (suitable (ecdsa C).r x h1) (candidate H C.n (later H C.n h s j))) (tries : ℕ) :
    loop C x h1 (G := G) s (tries + n) = (loop C x h1 (G := G) (later H C.n h s n) tries).map id (· + n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, step C same x h1 h, dif_no (c := Accepts _ (candidate H C.n s)) (no 0 (by omega)),
      ih (later H C.n h s 1) fun j hj => no (j + 1) (by omega)]; rfl

/-- Where our loop ends, theirs gives up while its bound is too small, and gives our result from then on. -/
theorem search_some (K V : Vector Byte H.L) {k} (e : search H (suitable (ecdsa C).r x h1) K V h = some k) :
    ∃ n, ∀ tries, Spec.Ecdsa.Rfc6979.search C G H.L x (bits2int C.n h1) K.toList V.toList tries =
      if tries ≤ n then (none, tries) else (some (values (pair (ecdsa C).r x h1 k)), n + 1) := by
  obtain ⟨n, e, hk, no⟩ := (search_eq_some ..).1 e
  refine ⟨n, fun tries => ?_⟩
  split
  · simpa [loop, Spec.Ecdsa.Rfc6979.search] using refuses C same x h1 h tries (K, V) (fun j hj => no j (by omega)) 0
  · obtain ⟨k, r⟩ := k
    obtain ⟨t, rfl⟩ : ∃ t, tries = t + 1 + n := ⟨tries - 1 - n, by omega⟩
    cases e
    refine (refuses C same x h1 h n (K, V) no _).trans ?_
    rw [step C same x h1 h, dif_yes ⟨r, hk⟩, Nat.add_comm n]; rfl

/-- Where our loop never ends, theirs gives up for every bound. -/
theorem search_none (K V : Vector Byte H.L) (e : search H (suitable (ecdsa C).r x h1) K V h = none) (tries : ℕ) :
    Spec.Ecdsa.Rfc6979.search C G H.L x (bits2int C.n h1) K.toList V.toList tries = (none, tries) := by
  have no (n : ℕ) : ¬Accepts (suitable (ecdsa C).r x h1) (candidate H C.n (later H C.n h (K, V) n)) := by
    induction n using Nat.strongRecOn with | _ n ih => ?_
    exact fun a => nomatch e.symm.trans ((search_eq_some (k := ⟨_, a.1⟩) ..).2 ⟨n, rfl, a.2, ih⟩)
  simpa [loop, Spec.Ecdsa.Rfc6979.search] using refuses C same x h1 h tries (K, V) (fun j _ => no j) 0

omit h1 h
variable (h1 : Bytes) (h : H.B + H.L + 1 + 2 * rolen C.n < H.max)

private theorem sign_eq (tries : ℕ) :
    let s := seed H (int2octets C.n x ++ bits2octets C.n (bitsOfBytesMsb h1))
    Spec.Ecdsa.Rfc6979.sign C G H.L tries x h1 =
      Spec.Ecdsa.Rfc6979.search C G H.L x (bits2int C.n (bitsOfBytesMsb h1)) s.1.toList s.2.toList tries := by
  have := x.2
  rw [Spec.Ecdsa.Rfc6979.sign, if_yes (by omega), init C same x h1 h, ← bits2int_eq]; rfl

/-- All keys in range and all hash values of whole bytes, where 3.2 ends. -/
theorem sign_some {k} (e : kOfHash H (suitable (ecdsa C).r x (bitsOfBytesMsb h1)) x (bitsOfBytesMsb h1) h = some k) :
    ∃ n, ∀ tries, Spec.Ecdsa.Rfc6979.sign C G H.L tries x h1 =
      if tries ≤ n then (none, tries) else (some (values (pair (ecdsa C).r x (bitsOfBytesMsb h1) k)), n + 1) := by
  simp only [sign_eq C same x h1 h]; exact search_some C same x _ _ _ _ e

/-- The same, where 3.2 never ends. -/
theorem sign_none (e : kOfHash H (suitable (ecdsa C).r x (bitsOfBytesMsb h1)) x (bitsOfBytesMsb h1) h = none)
    (tries : ℕ) : Spec.Ecdsa.Rfc6979.sign C G H.L tries x h1 = (none, tries) := by
  simp only [sign_eq C same x h1 h]; exact search_none C same x _ _ _ _ e tries

omit same x h in
/-- Theirs also takes keys out of range, and refuses them. -/
theorem sign_range (hlen tries : ℕ) {x : ℕ} (h : ¬(1 ≤ x ∧ x ≤ C.n - 1)) :
    Spec.Ecdsa.Rfc6979.sign C G hlen tries x h1 = (none, 0) := if_no (by omega) ..

omit h1 h in
/-- All keys in range and all messages that the hash function admits: each signature of theirs, under any bound, is
ours, and each of ours is theirs under some bound. -/
theorem signDeterministic_eq (m : Bytes) (h) (σ : ℕ × ℕ) :
    (∃ tries, (Spec.Ecdsa.Rfc6979.sign C G H.L tries x (G.hash m)).1 = some σ) ↔
      (signDeterministic H (ecdsa C).r x m h).map values = some σ := by
  rw [same.hash m h.1, signDeterministic, k]
  cases e : kOfHash H _ x _ h.2 with
  | none => simp [sign_none C same x _ h.2 e]
  | some k =>
    obtain ⟨n, e⟩ := sign_some C same x _ h.2 e
    refine ⟨fun ⟨t, ht⟩ => ?_, fun e' => ⟨n + 1, by rwa [e, if_no (by omega)]⟩⟩
    rw [e] at ht
    split at ht
    · cases ht
    · exact ht

end Agree.Rfc6979
