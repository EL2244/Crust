import Mathlib.Data.Int.CardIntervalMod
import Standards.Rfc9383.Lemmas
import Theorems.Rfc9382.Curves

/-! RFC 9383: what the text asserts, in any group. `Theorems.Rfc9382` shows that the curves are such groups. -/
namespace Standards.Rfc9383
open Rfc9382 (Group len prefixed_inj halves_append)

/-! ## Registration -/

theorem minimumLength_P256 : minimumLength Sp800186.P256.n 64 = 640 := by decide +kernel

theorem derive_eq (G : Group) {n : ℕ} (PBKDF : Bytes → Vector Byte (2 * n)) {pw P V : Bytes}
    (h : pw.length < 2 ^ 64 ∧ P.length < 2 ^ 64 ∧ V.length < 2 ^ 64) (hn : Sec1.clog2 G.p + 64 ≤ 8 * n) :
    let output := (PBKDF ((len pw h.1).toList ++ pw ++ len P h.2.1 ++ P ++ len V h.2.2 ++ V)).toList
    derive G PBKDF pw P V h (by unfold minimumLength; omega) =
      (.ofNat _ (natOfBytesBE (output.take n)), .ofNat _ (natOfBytesBE (output.drop n))) := by
  have m (a : ℕ) : a mod G.p = .ofNat _ a := Fin.ext (by rw [Fin.val_ofNat]; exact_mod_cast val_mod a G.p)
  simp only [derive, Rfc9382.halves, toList_first, m]
  rw [List.take_of_length_le (l := List.drop ..) (by simp; omega)]; rfl

/-- A number of `n ≥ ⌈log₂ p⌉ + k` random bits, reduced modulo `p`, falls into any set `T` of residues with a
probability that is within `2^-k` of that for a uniform residue. -/
theorem bias {p n k : ℕ} (hp : 0 < p) (hn : Sec1.clog2 p + k ≤ n) {T : Finset ℕ} (hT : T ⊆ .range p) :
    |(((Finset.range (2 ^ n)).filter (· % p ∈ T)).card / 2 ^ n - T.card / p : ℚ)| ≤ 1 / 2 ^ k := by
  have p0 : (0 : ℚ) < p := by exact_mod_cast hp
  have each (v) (hv : v ∈ T) : |(((Finset.range (2 ^ n)).filter (· % p = v)).card - 2 ^ n / p : ℚ)| ≤ 1 := by
    have lt := Finset.mem_range.1 (hT hv)
    have := Nat.count_modEq_card (2 ^ n) hp v
    simp only [Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_eq_of_lt lt] at this
    have d : (2 ^ n / p : ℚ) = (2 ^ n / p : ℕ) + (2 ^ n % p : ℕ) / p := by
      rw [div_eq_iff p0.ne', add_mul, div_mul_cancel₀ _ p0.ne']; exact_mod_cast (Nat.div_add_mod' ..).symm
    have : ((2 ^ n % p : ℕ) / p : ℚ) ≤ 1 := (div_le_one p0).2 (by exact_mod_cast (Nat.mod_lt _ hp).le)
    have : (0 : ℚ) ≤ (2 ^ n % p : ℕ) / p := by positivity
    rw [‹Finset.card _ = _›, d, abs_le]; split_ifs <;> push_cast at * <;> constructor <;> linarith
  have sum : (((Finset.range (2 ^ n)).filter (· % p ∈ T)).card - T.card * (2 ^ n / p) : ℚ) =
      ∑ v ∈ T, (((Finset.range (2 ^ n)).filter (· % p = v)).card - 2 ^ n / p : ℚ) := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]; simp
  have le : |(((Finset.range (2 ^ n)).filter (· % p ∈ T)).card - T.card * (2 ^ n / p) : ℚ)| ≤ 2 ^ Sec1.clog2 p := by
    rw [sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ each).trans ?_)
    have := (Finset.card_le_card hT).trans_eq (Finset.card_range p) |>.trans (Sec1.le_two_pow_clog2 p)
    simpa using (by exact_mod_cast this)
  rw [show ∀ c t : ℚ, c / 2 ^ n - t / p = (c - t * (2 ^ n / p)) / 2 ^ n from fun c t => by field_simp, abs_div,
    abs_of_pos (a := (2 : ℚ) ^ n) (by positivity), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right le (by positivity)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hn)

/-- Over all outputs of the PBKDF, `w0` and `w1` are independent, and each is distributed like the residue in `bias`. -/
theorem card_derive (G : Group) {n : ℕ} {pw P V h hn} (T₀ T₁ : Finset ℕ) :
    Nat.card {out : Vector Byte (2 * n) // let (w0, w1) := derive G (fun _ => out) pw P V h hn; w0.val ∈ T₀ ∧ w1.val ∈ T₁} =
      ((Finset.range (2 ^ (8 * n))).filter (· % G.p ∈ T₀)).card * ((Finset.range (2 ^ (8 * n))).filter (· % G.p ∈ T₁)).card := by
  have inj {X Y : Bytes} (l : X.length = Y.length) (e : natOfBytesBE X = natOfBytesBE Y) : X = Y :=
    List.reverse_injective (natOfBytesLE_injective (by simpa) e)
  have onto {a} (l : a < 2 ^ (8 * n)) : natOfBytesBE (bytesBE (n := n) (.ofNatLT a l)) = a := natOfBytesBE_bytesBE _
  have lt {X : Bytes} (l : X.length = n) : natOfBytesBE X < 2 ^ (8 * n) := by
    rw [← natOfBitsMsb_bitsOfBytesMsb]; exact Nat.lt_pow_two_of_testBit _ fun i hi => by
      simp [natOfBitsMsb, testBit_natOfBitsLsb, l, hi]
  simp only [derive_eq G (n := n) _ h (by unfold minimumLength at hn; omega), GF.val_ofNat]
  rw [← Finset.card_product, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (.ofBijective (fun out => ⟨(natOfBytesBE (out.1.toList.take n), natOfBytesBE (out.1.toList.drop n)), ?_⟩)
    ⟨fun X Y e => ?_, fun ⟨(a, b), m⟩ => ?_⟩)
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨lt (by simp; omega), out.2.1⟩, lt (by simp; omega), out.2.2⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at e
    refine Subtype.ext (Vector.toList_inj.1 ?_)
    rw [← List.take_append_drop n X.1.toList, inj (by simp) e.1, inj (by simp) e.2, List.take_append_drop]
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at m
    obtain ⟨out, ea, eb⟩ : ∃ out : Vector Byte (2 * n),
        natOfBytesBE (out.toList.take n) = a ∧ natOfBytesBE (out.toList.drop n) = b :=
      ⟨(bytesBE (n := n) (.ofNatLT a m.1.1) ++ bytesBE (n := n) (.ofNatLT b m.2.1)).cast (by omega), by
        rw [Vector.toList_cast, Vector.toList_append, List.take_left' (by simp), List.drop_left' (by simp)]
        exact ⟨onto _, onto _⟩⟩
    exact ⟨⟨out, by rw [ea, eb]; exact ⟨m.1.2, m.2.2⟩⟩, Subtype.ext (Prod.ext ea eb)⟩

variable {Γ : Type} [AddCommGroup Γ]

/-- The elements that a party accepts are those of order `p`. -/
theorem not_in_subgroup_iff {G : Group} {φ : Γ → G} (h : G.IsGroup φ) (co : G.h.Coprime G.p) (a : Γ) :
    not_in_subgroup (φ a) ↔ addOrderOf a ≠ G.p := by
  have := Fact.mk h.prime
  simp only [not_in_subgroup, decide_eq_true_eq, Ne, h.mul, h.eq_I, addOrderOf_eq_prime_iff, not_and_or, not_not]
  refine or_congr_right' fun hp => ⟨fun e => ?_, by rintro rfl; simp⟩
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes co (addOrderOf_dvd_of_nsmul_eq_zero e)
    (addOrderOf_dvd_of_nsmul_eq_zero (not_not.1 hp)))

/-- The cofactor annihilates every element whose order is prime to `p`. -/
theorem cofactor_smul {G : Group} {φ : Γ → G} (h : G.IsGroup φ) {a : Γ} (small : (addOrderOf a).Coprime G.p) :
    G.h • φ a = G.I := by
  rw [h.mul, h.eq_I, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact small.dvd_of_dvd_mul_left (h.card ▸ addOrderOf_dvd_natCard a)

namespace Ciphersuite
variable {S : Ciphersuite}

/-- The transcript determines all that enters it, and whether there is a context. -/
theorem TT_inj {C C' P P' V V' X X' Y Y' Z Z' W W' w0 w0' h h'} :
    S.TT C P V X Y Z W w0 h = S.TT C' P' V' X' Y' Z' W' w0' h' ↔
      C = C' ∧ P = P' ∧ V = V' ∧ S.G.encode X = S.G.encode X' ∧ S.G.encode Y = S.G.encode Y' ∧
        S.G.encode Z = S.G.encode Z' ∧ S.G.encode W = S.G.encode W' ∧ w0 = w0' := by
  have last {s s' r : Bytes} {h h'} : (len s h).toList ++ s = (len s' h').toList ++ (s' ++ r) ↔
      s = s' ∧ [] = r := by simpa using prefixed_inj (R := [])
  have last' {s s' : Bytes} {h h'} : (len s h).toList ++ s = (len s' h').toList ++ s' ↔ s = s' := by
    simpa using last (r := [])
  have ne {s : Bytes} {h} : [] ≠ (len s h).toList ++ s := fun e => by
    have := congrArg List.length e; simp at this; omega
  unfold TT
  rcases C with _ | C <;> rcases C' with _ | C' <;>
    simp only [List.append_assoc, List.nil_append, prefixed_inj, ← S.G.encodeScalar_inj, true_and, Option.some.injEq,
      reduceCtorEq, false_and, iff_false]
  · rw [last']
  · simp only [last, ne, and_false, not_false_eq_true]
  · simp only [eq_comm (b := _ ++ (S.G.encodeScalar w0').toList), last, ne, and_false, not_false_eq_true]
  · rw [last']

theorem K_confirm_append (K_main) : ∃ h, (S.K_confirm K_main).1.toList ++ (S.K_confirm K_main).2.toList =
    (S.KDF [] K_main (Rfc8032.ascii "ConfirmationKeys") (2 * S.k) h).toList :=
  ⟨_, by unfold K_confirm; exact halves_append ..⟩

/-- The Verifier has the record for the Prover's `w0` and `w1`, each receives the messages of the other, and both end
with the same key. -/
def Exchange (S : Ciphersuite) (Context idProver idVerifier : Bytes) (w0 w1 x y : GF S.G.p)
    (short : S.Short Context idProver idVerifier) : Prop :=
  let prover := A.Prover S Context idProver idVerifier w0 w1 x short
  let verifier := A.Verifier S Context idProver idVerifier w0 (S.L w1) y short
  ∃ X Y confirmV confirmP K_shared,
    prover.on [] = (none, [X]) ∧
    verifier.on [X] = (none, [Y, confirmV]) ∧
    prover.on [Y, confirmV] = (some K_shared, [X, confirmP]) ∧
    verifier.on [X, confirmP] = (some K_shared, [Y, confirmV])

variable {φ : Γ → S.G} (h : S.G.IsGroup φ) {P M N : Γ} (hP : φ P = S.G.P) (hM : φ M = S.M) (hN : φ N = S.N)
include h hP hM hN

/-- The Prover and the Verifier compute the same `Z` and `V`, for any `M` and `N` in the group, such as `N = I`. -/
theorem Z_V_eq (w0 w1 x y) :
    (S.proverZ w0 x (S.shareV w0 y) = φ ((S.G.h * x.val * y.val) • P) ∧
      S.verifierZ w0 y (S.shareP w0 x) = φ ((S.G.h * x.val * y.val) • P)) ∧
    (S.proverV w0 w1 (S.shareV w0 y) = φ ((S.G.h * w1.val * y.val) • P) ∧
      S.verifierV y (S.L w1) = φ ((S.G.h * w1.val * y.val) • P)) := by
  simp only [proverZ, verifierZ, proverV, verifierV, shareP, shareV, L, ← hP, ← hM, ← hN, h.mul, h.add, h.sub,
    add_sub_cancel_right, smul_smul, mul_right_comm, and_self]

/-- The shares are accepted unless they are `I`. -/
theorem shares_accepted (co : S.G.h.Coprime S.G.p) (oM : S.G.p • M = 0) (oN : S.G.p • N = 0) (w0 x y) :
    (not_in_subgroup (S.shareP w0 x) ↔ S.shareP w0 x = S.G.I) ∧
      (not_in_subgroup (S.shareV w0 y) ↔ S.shareV w0 y = S.G.I) := by
  have := Fact.mk h.prime
  obtain ⟨P', e, o⟩ := h.order
  obtain rfl := h.injective (hP.trans e.symm)
  have oP : S.G.p • P = 0 := o ▸ addOrderOf_nsmul_eq_zero P
  simp only [shareP, shareV, ← hP, ← hM, ← hN, h.mul, h.add, not_in_subgroup_iff h co, h.eq_I, Ne,
    addOrderOf_eq_prime_iff, smul_add, smul_comm S.G.p, oM, oN, oP, smul_zero, add_zero, true_and, not_not, and_self]

/-- The protocol completes if the shares are accepted. -/
theorem complete (Context idProver idVerifier w0 w1 x y short)
    (hX : ¬not_in_subgroup (S.shareP w0 x)) (hY : ¬not_in_subgroup (S.shareV w0 y)) :
    S.Exchange Context idProver idVerifier w0 w1 x y short := by
  have a : S.G.decode (S.G.encode (S.shareP w0 x)) = some (S.shareP w0 x) := by
    simp only [shareP, ← hP, ← hM, h.mul, h.add, h.decode_encode]
  have b : S.G.decode (S.G.encode (S.shareV w0 y)) = some (S.shareV w0 y) := by
    simp only [shareV, ← hP, ← hN, h.mul, h.add, h.decode_encode]
  obtain ⟨⟨z, z'⟩, v, v'⟩ := Z_V_eq h hP hM hN w0 w1 x y
  let r := A.results S Context idProver idVerifier (S.shareP w0 x) (S.shareV w0 y)
    (φ ((S.G.h * x.val * y.val) • P)) (φ ((S.G.h * w1.val * y.val) • P)) w0 short
  exact ⟨S.G.encode (S.shareP w0 x), S.G.encode (S.shareV w0 y), r.2.2, r.2.1, r.1, by
    simp [A.Prover_on, A.Verifier_on, a, b, z, z', v, v', hX, hY, Option.filter_some, r]⟩

omit hP hM hN

/-- The Prover ends with a key only if the first message is an element of order `p` and the second is `confirmV`. -/
theorem Prover_eq_some (co : S.G.h.Coprime S.G.p) {Context idProver idVerifier w0 w1 x short arriving K_shared} :
    ((A.Prover S Context idProver idVerifier w0 w1 x short).on arriving).1 = some K_shared ↔ ∃ Y rest,
      let r := A.results S Context idProver idVerifier (S.shareP w0 x) (φ Y) (S.proverZ w0 x (φ Y))
        (S.proverV w0 w1 (φ Y)) w0 short
      addOrderOf Y = S.G.p ∧ arriving = S.G.encode (φ Y) :: r.2.2 :: rest ∧ K_shared = r.1 := by
  have ok (a) : not_in_subgroup (φ a) = false ↔ addOrderOf a = S.G.p := by simp [← Bool.not_eq_true, not_in_subgroup_iff h co]
  rw [A.Prover_on]
  constructor
  · rcases arriving with _ | ⟨m, _ | ⟨c, rest⟩⟩ <;> simp only <;> split <;>
      simp_all [h.decode, apply_ite Prod.fst, Option.filter_eq_some_iff]
    rename_i e; obtain ⟨⟨⟨Q, rfl⟩, rfl⟩, e⟩ := e
    exact fun e₁ e₂ => ⟨Q, (ok Q).1 e, ⟨rfl, rfl⟩, e₂.symm⟩
  · rintro ⟨Q, rest, o, rfl, rfl⟩; simp [h.decode_encode, Option.filter_some, (ok Q).2 o]

/-- The Verifier ends with a key only if the first message is an element of order `p` and the second is `confirmP`. -/
theorem Verifier_eq_some (co : S.G.h.Coprime S.G.p) {Context idProver idVerifier w0 L y short arriving K_shared} :
    ((A.Verifier S Context idProver idVerifier w0 L y short).on arriving).1 = some K_shared ↔ ∃ X rest,
      let r := A.results S Context idProver idVerifier (φ X) (S.shareV w0 y) (S.verifierZ w0 y (φ X))
        (S.verifierV y L) w0 short
      addOrderOf X = S.G.p ∧ arriving = S.G.encode (φ X) :: r.2.1 :: rest ∧ K_shared = r.1 := by
  have ok (a) : not_in_subgroup (φ a) = false ↔ addOrderOf a = S.G.p := by simp [← Bool.not_eq_true, not_in_subgroup_iff h co]
  rw [A.Verifier_on]
  constructor
  · rcases arriving with _ | ⟨m, _ | ⟨c, rest⟩⟩ <;> split <;> simp_all [h.decode, Option.filter_eq_some_iff]
    rename_i e; obtain ⟨⟨⟨Q, rfl⟩, rfl⟩, e⟩ := e
    exact fun e₁ e₂ => ⟨Q, (ok Q).1 e, ⟨rfl, rfl⟩, e₂.symm⟩
  · rintro ⟨Q, rest, o, rfl, rfl⟩; simp [h.decode_encode, Option.filter_some, (ok Q).2 o]

end Ciphersuite

/-- With SHA-512, the strings can be as long as `len` allows. -/
theorem short_longest :
    P256_SHA512_HKDF_HMAC.Short (.replicate (2 ^ 64 - 1) 0) (.replicate (2 ^ 64 - 1) 0) (.replicate (2 ^ 64 - 1) 0) := by
  simp only [Ciphersuite.Short, List.length_replicate]; decide +kernel

/-- The rows of Table 1. -/
def table1 := [P256_SHA256_HKDF_HMAC, P256_SHA512_HKDF_HMAC, P384_SHA256_HKDF_HMAC, P384_SHA512_HKDF_HMAC,
  P521_SHA512_HKDF_HMAC, edwards25519_SHA256_HKDF_HMAC, edwards448_SHA512_HKDF_HMAC, P256_SHA256_HKDF_CMAC,
  P256_SHA512_HKDF_CMAC]

/-- The lengths of the confirmation keys, in bits. -/
theorem table1_lengths : table1.map (fun S => 8 * S.k) = [256, 512, 256, 512, 512, 256, 512, 128, 128] := rfl

open Rfc9382 (P256.valid P384.valid P521.valid edwards25519.valid edwards448.valid) in
/-- The protocol completes unless a share is `I`. -/
theorem table1_complete : ∀ S ∈ table1, ∀ Context idProver idVerifier w0 w1 x y short,
    S.shareP w0 x ≠ S.G.I → S.shareV w0 y ≠ S.G.I → S.Exchange Context idProver idVerifier w0 w1 x y short := by
  have one {S : Ciphersuite} : Rfc9382.Points.Valid ⟨S.G, S.M, S.N⟩ → ∀ Context idProver idVerifier w0 w1 x y short,
      S.shareP w0 x ≠ S.G.I → S.shareV w0 y ≠ S.G.I → S.Exchange Context idProver idVerifier w0 w1 x y short
    | ⟨_, _, _, h, co, _, _, hM, hN, oM, oN⟩, _, _, _, w0, _, x, y, _, hX, hY =>
      let ⟨_, hP, _⟩ := h.order
      have := Ciphersuite.shares_accepted h hP hM hN co (oM ▸ addOrderOf_nsmul_eq_zero _)
        (oN ▸ addOrderOf_nsmul_eq_zero _) w0 x y
      Ciphersuite.complete h hP hM hN _ _ _ _ _ _ _ _ (mt this.1.1 hX) (mt this.2.1 hY)
  simp only [table1, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one P256.valid, one P256.valid, one P384.valid, one P384.valid, one P521.valid, one edwards25519.valid,
    one edwards448.valid, one P256.valid, one P256.valid⟩

end Standards.Rfc9383
