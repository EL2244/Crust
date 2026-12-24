import Standards.Rfc9382.Lemmas
import Theorems.Sec1.Conversions

/-! RFC 9382, sections 3, 4 and 7, in any group. -/
namespace Standards.Rfc9382

/-- The elements are those of a group `Γ` of order `p h` under the map `φ`, `P` has the prime order `p`, and `decode`
inverts `encode`. -/
structure Group.IsGroup (G : Group) {Γ : Type} [AddCommGroup Γ] (φ : Γ → G) : Prop where
  injective : φ.Injective
  zero : φ 0 = G.I
  add : ∀ a b, φ a + φ b = φ (a + b)
  sub : ∀ a b, φ a - φ b = φ (a - b)
  mul : ∀ (k : ℕ) a, k • φ a = φ (k • a)
  decode : ∀ s X, G.decode s = some X ↔ X ∈ Set.range φ ∧ G.encode X = s
  prime : G.p.Prime
  order : ∃ P, φ P = G.P ∧ addOrderOf P = G.p
  card : Nat.card Γ = G.p * G.h

theorem len_nil : len [] = .replicate 8 0 := by decide

theorem natOfBytesLE_len (S : Bytes) (h) : natOfBytesLE (len S h) = S.length := natOfBytesLE_bytesLE _

/-- A string after its length is determined by what begins with the two. -/
theorem prefixed_inj {S S' R R' : Bytes} {h h'} :
    (len S h).toList ++ (S ++ R) = (len S' h').toList ++ (S' ++ R') ↔ S = S' ∧ R = R' := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  exact List.append_inj e₂ (by rw [← natOfBytesLE_len S h, e₁, natOfBytesLE_len])

theorem Group.natOfBytesBE_encodeScalar (G : Group) (w : GF G.p) : natOfBytesBE (G.encodeScalar w) = w.val :=
  Sec1.octetsToInteger_elementToOctets (K := .prime G.p) w

theorem Group.encodeScalar_inj (G : Group) {w w' : GF G.p} :
    (G.encodeScalar w).toList = (G.encodeScalar w').toList ↔ w = w' :=
  ⟨fun e => GF.ext (by rw [← G.natOfBytesBE_encodeScalar w, e, natOfBytesBE_encodeScalar]), by rintro rfl; rfl⟩

variable {Γ : Type} [AddCommGroup Γ]

namespace Group.IsGroup
variable {G : Group} {φ : Γ → G} (h : G.IsGroup φ)
include h

theorem decode_encode (a : Γ) : G.decode (G.encode (φ a)) = some (φ a) := (h.decode ..).2 ⟨⟨a, rfl⟩, rfl⟩

theorem encode_inj {a b : Γ} : G.encode (φ a) = G.encode (φ b) ↔ a = b :=
  ⟨fun e => h.injective (Option.some.inj (by rw [← h.decode_encode, e, h.decode_encode])), by rintro rfl; rfl⟩

theorem eq_I {a : Γ} : φ a = G.I ↔ a = 0 := by rw [← h.zero, h.injective.eq_iff]

theorem hasOrderP_iff (a : Γ) : G.hasOrderP (φ a) ↔ addOrderOf a = G.p := by
  have := Fact.mk h.prime
  simp only [hasOrderP, decide_eq_true_eq, Ne, h.mul, h.eq_I, addOrderOf_eq_prime_iff]; exact and_comm

end Group.IsGroup

namespace Ciphersuite
variable {S : Ciphersuite}

/-- The transcript determines all that enters it. -/
theorem TT_inj {A B A' B' pA pB K pA' pB' K' w w' h h'} : S.TT A B pA pB K w h = S.TT A' B' pA' pB' K' w' h' ↔
    A = A' ∧ B = B' ∧ S.G.encode pA = S.G.encode pA' ∧ S.G.encode pB = S.G.encode pB' ∧
      S.G.encode K = S.G.encode K' ∧ w = w' := by
  unfold TT
  simp only [List.append_assoc, prefixed_inj, ← S.G.encodeScalar_inj]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_))))
  simpa using prefixed_inj (R := []) (R' := [])

theorem secrets_append (TT h) : (S.secrets TT h).1.toList ++ (S.secrets TT h).2.toList = (S.Hash TT h).toList := by
  unfold secrets; exact halves_append ..

theorem confirmationKeys_append (Ka AAD) : ∃ h, (S.confirmationKeys Ka AAD).1.toList ++ (S.confirmationKeys Ka AAD).2.toList =
    (S.KDF Ka [] (Rfc8032.ascii "ConfirmationKeys" ++ AAD.1) (2 * S.k) h).toList :=
  ⟨_, by unfold confirmationKeys; exact halves_append ..⟩

/-- The keys have at least 128 bits. -/
theorem length_keys : 128 ≤ 8 * (S.Hash.L / 2) ∧ 128 ≤ 8 * S.k := by have := S.sizes; omega

/-- A and B share their inputs and receive each other's messages, and both end with the same key. -/
def Exchange (S : Ciphersuite) (A B : Bytes) (AAD : AAD) (w x y : GF S.G.p) (short : S.Short A B) : Prop :=
  ∃ pA pB cA cB Ke,
  (S.partyA A B AAD w x short).on [] = (none, [pA]) ∧
  (S.partyB A B AAD w y short).on [pA] = (none, [pB]) ∧
  (S.partyA A B AAD w x short).on [pB] = (none, [pA, cA]) ∧
  (S.partyB A B AAD w y short).on [pA, cA] = (some Ke, [pB, cB]) ∧
  (S.partyA A B AAD w x short).on [pB, cB] = (some Ke, [pA, cA])

variable {φ : Γ → S.G} (h : S.G.IsGroup φ) {P M N : Γ} (hP : φ P = S.G.P) (hM : φ M = S.M) (hN : φ N = S.N)
include h

section
include hP hM hN

/-- A and B calculate the same `K`, which is `h x y P`. -/
theorem K_eq (w x y) : S.KA w x (S.pB w y) = φ ((S.G.h * x.val * y.val) • P) ∧
    S.KB w y (S.pA w x) = φ ((S.G.h * x.val * y.val) • P) := by
  simp only [KA, KB, pA, pB, ← hP, ← hM, ← hN, h.mul, h.add, h.sub, add_sub_cancel_left, smul_smul, mul_right_comm,
    and_self]

/-- The protocol completes for any `M` and `N` in the group, such as `M = N`. -/
theorem complete (A B AAD w x y short) : S.Exchange A B AAD w x y short := by
  have a : S.G.decode (S.G.encode (S.pA w x)) = some (S.pA w x) := by
    simp only [pA, ← hP, ← hM, h.mul, h.add, h.decode_encode]
  have b : S.G.decode (S.G.encode (S.pB w y)) = some (S.pB w y) := by
    simp only [pB, ← hP, ← hN, h.mul, h.add, h.decode_encode]
  have k := (K_eq h hP hM hN w x y).2.trans (K_eq h hP hM hN w x y).1.symm
  let r := S.results A B AAD (S.pA w x) (S.pB w y) (S.KA w x (S.pB w y)) w short
  exact ⟨S.G.encode (S.pA w x), S.G.encode (S.pB w y), r.2.1, r.2.2, r.1, by simp [partyA_on, partyB_on, a, b, k, r]⟩

end

include hM hN in
/-- `K` lies in the subgroup that `p` annihilates, and depends only on the class of the received element modulo the
elements that `h` annihilates. -/
theorem K_quotient (w x) (Q : Γ) {T : Γ} (hT : S.G.h • T = 0) :
    (S.KA w x (φ (Q + T)) = S.KA w x (φ Q) ∧ S.G.p • S.KA w x (φ Q) = S.G.I) ∧
    (S.KB w x (φ (Q + T)) = S.KB w x (φ Q) ∧ S.G.p • S.KB w x (φ Q) = S.G.I) := by
  have key (R : Γ) : (S.G.h * x.val) • (Q + T - R) = (S.G.h * x.val) • (Q - R) ∧
      S.G.p • (S.G.h * x.val) • (Q - R) = 0 :=
    ⟨by rw [add_sub_right_comm, smul_add, mul_nsmul T, hT, smul_zero, add_zero],
      by rw [smul_smul, ← mul_assoc, mul_nsmul, ← h.card, card_nsmul_eq_zero', smul_zero]⟩
  simp only [KA, KB, ← hM, ← hN, h.mul, h.sub, key, h.zero, and_self]

/-- A ends with a key only if the first message is an element of the group and the second is `cB`. -/
theorem partyA_eq_some {A B AAD w x short arriving Ke} :
    ((S.partyA A B AAD w x short).on arriving).1 = some Ke ↔ ∃ Q rest,
      let r := S.results A B AAD (S.pA w x) (φ Q) (S.KA w x (φ Q)) w short
      arriving = S.G.encode (φ Q) :: r.2.2 :: rest ∧ Ke = r.1 := by
  rw [partyA_on]
  constructor
  · rcases arriving with _ | ⟨m, _ | ⟨c, rest⟩⟩ <;> split <;> simp_all [h.decode]
    rename_i e; obtain ⟨⟨Q, rfl⟩, rfl⟩ := e
    exact fun e₁ e₂ => ⟨Q, ⟨rfl, rfl⟩, e₂.symm⟩
  · rintro ⟨Q, rest, rfl, rfl⟩; simp [h.decode_encode]

/-- B ends with a key only if the first message is an element of the group and the second is `cA`. -/
theorem partyB_eq_some {A B AAD w y short arriving Ke} :
    ((S.partyB A B AAD w y short).on arriving).1 = some Ke ↔ ∃ Q rest,
      let r := S.results A B AAD (φ Q) (S.pB w y) (S.KB w y (φ Q)) w short
      arriving = S.G.encode (φ Q) :: r.2.1 :: rest ∧ Ke = r.1 := by
  rw [partyB_on]
  constructor
  · rcases arriving with _ | ⟨m, _ | ⟨c, rest⟩⟩ <;> split <;> simp_all [h.decode, apply_ite Prod.fst]
    rename_i e; obtain ⟨⟨Q, rfl⟩, rfl⟩ := e
    exact fun e₁ e₂ => ⟨Q, ⟨rfl, rfl⟩, e₂.symm⟩
  · rintro ⟨Q, rest, rfl, rfl⟩; simp [h.decode_encode]

end Ciphersuite
end Standards.Rfc9382
