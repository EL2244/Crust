import Standards.Rfc9381.Lemmas
import Theorems.Rfc6979.Conversions
import Theorems.Rfc8017.Primitives

/-! Sections 5.1 to 5.4, for any options that have the meanings of section 5. -/
namespace Standards.Rfc9381

/-- `qLen` is the least number with `2^(8 qLen) > q`. -/
theorem Options.qLen_least (S : Options) : IsLeast {n | S.q < 2 ^ (8 * n)} S.qLen := by
  have ⟨h1, h2⟩ := Rfc6979.qlen_least S.q
  refine ⟨h1.trans_le (Nat.pow_le_pow_right two_pos (Rfc6979.qlen_le_rlen _)), fun n hn => ceilDiv_le ?_⟩
  simpa [mul_comm] using h2 hn

/-- The options describe a finite group `E` of points, and the conversions are inverse to each other. -/
structure Options.Model (S : Options) (E : Type) [AddCommGroup E] where
  val : E → S.Point
  base : E
  injective : val.Injective
  val_zero : val 0 = S.identity
  val_sub : ∀ P Q, val (P - Q) = val P - val Q
  val_nsmul : ∀ (k : ℕ) P, val (k • P) = k * val P
  val_base : val base = S.B
  prime : S.q.Prime
  order : addOrderOf base = S.q
  card : Nat.card E = S.cofactor * S.q
  coprime : ¬S.q ∣ S.cofactor
  int_to_string : ∀ {a len s}, S.int_to_string a len = some s ↔ S.string_to_int s.toList = a
  fits : ∀ {a len}, a < 256 ^ len → (S.int_to_string a len).isSome
  on_curve : ∀ {s P}, S.string_to_point s = some P → P ∈ Set.range val
  string_to_point : ∀ P, S.string_to_point (S.point_to_string (val P)) = some (val P)
  canonical : ∀ {s P}, s.length = S.ptLen → S.string_to_point s = some P → S.point_to_string P = s

namespace Options.Model
variable {S : Options} {E : Type} [AddCommGroup E] (M : S.Model E)

/-- The model does not depend on the name of the suite. -/
def withSuite (suite_string sizes) : Model { S with suite_string, sizes } E := { M with }

/-- The subgroup `G`. -/
def G : Set S.Point := M.val '' AddSubgroup.zmultiples M.base

theorem mem_G {H} : H ∈ M.G ↔ ∃ P, M.val P = H ∧ S.q • P = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, rfl, by rw [smul_comm, ← M.order, addOrderOf_nsmul_eq_zero, smul_zero]⟩
  · rintro ⟨P, rfl, hP⟩
    refine ⟨P, by_contra fun n => M.coprime ?_, rfl⟩
    have := Fact.mk M.prime
    have o : addOrderOf (P : E ⧸ AddSubgroup.zmultiples M.base) = S.q :=
      addOrderOf_eq_prime (by rw [← QuotientAddGroup.mk_nsmul, hP]; rfl) (mt (QuotientAddGroup.eq_zero_iff _).1 n)
    have c := (AddSubgroup.zmultiples M.base).card_eq_card_quotient_mul_card_addSubgroup
    rw [M.card, Nat.card_zmultiples, M.order, Nat.mul_left_inj M.prime.ne_zero] at c
    exact c ▸ o ▸ addOrderOf_dvd_natCard _

theorem cofactor_mem_G (P : E) : S.cofactor * M.val P ∈ M.G :=
  M.mem_G.2 ⟨_, M.val_nsmul .., by rw [← mul_nsmul, ← M.card, card_nsmul_eq_zero']⟩

include M

theorem string_to_int_lt (s : Bytes) : S.string_to_int s < 2 ^ (8 * s.length) := by
  have := S.too_large (S.string_to_int s) s.length
  rw [M.int_to_string (s := first _ s) |>.2 (by simp)] at this
  rw [pow_mul]; exact lt_of_not_ge fun h => nomatch this h

/-- The strings of `ptLen` octets that are points. -/
theorem card_strings : Nat.card {s : Vector Byte S.ptLen // (S.string_to_point s).isSome} =
    Nat.card {P : E // (S.point_to_string (M.val P)).length = S.ptLen} := by
  refine (Nat.card_eq_of_bijective (fun P => ⟨Rfc8017.octets _ _ P.2, Option.isSome_of_eq_some (M.string_to_point P)⟩)
    ⟨fun P Q e => Subtype.ext (M.injective (Option.some.inj ?_)), fun ⟨s, h⟩ => ?_⟩).symm
  · rw [← M.string_to_point, ← M.string_to_point Q]; exact congrArg (S.string_to_point ·.1.toList) e
  · obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨P, rfl⟩ := M.on_curve e
    have := M.canonical Vector.length_toList e
    exact ⟨⟨P, by simp [this]⟩, Subtype.ext (Vector.toList_inj.1 this)⟩

/-- 5.4.1.1: the output is in `G`, and is not the identity. -/
theorem try_and_increment_mem_G {interpret salt alpha h H} (on : ∀ s P, interpret s = some P → P ∈ Set.range M.val)
    (e : ECVRF_encode_to_curve_try_and_increment S interpret salt alpha h = some H) : H ∈ M.G ∧ H ≠ S.identity := by
  obtain ⟨ctr, -, e, -⟩ := (try_and_increment_eq_some ..).1 e
  simp only [attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.dite_none_right_eq_some, Option.pure_def,
    Option.some.injEq, Option.filter_eq_some_iff, Option.map_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨_, -, _, ⟨_, e', rfl⟩, ne⟩ := e
  obtain ⟨P, rfl⟩ := on _ _ e'
  refine ⟨?_, ne⟩
  split_ifs with c
  · exact M.cofactor_mem_G P
  · have : S.cofactor ≠ 0 := fun e => M.coprime (e ▸ dvd_zero _)
    have e := M.cofactor_mem_G P
    rwa [show S.cofactor = 1 by omega, ← M.val_nsmul, one_nsmul] at e

theorem challenge_generation_lt (P1 P2 P3 P4 P5) : ECVRF_challenge_generation S P1 P2 P3 P4 P5 < 2 ^ (8 * S.cLen) := by
  obtain ⟨h, e⟩ := challenge_generation_eq S P1 P2 P3 P4 P5
  exact e ▸ (M.string_to_int_lt _).trans_le (Nat.pow_le_pow_right two_pos (by simp))

/-- Decoding is the inverse of step 8 in 5.1. -/
theorem decode_proof_eq_some {pi Gamma c s} : ECVRF_decode_proof S pi = some (Gamma, c, s) ↔
    Gamma ∈ Set.range M.val ∧ s < S.q ∧ ∃ c_string ∈ S.int_to_string c S.cLen, ∃ s_string ∈ S.int_to_string s S.qLen,
      pi.toList = S.point_to_string Gamma ++ c_string.toList ++ s_string.toList := by
  simp only [ECVRF_decode_proof, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.mem_def, M.int_to_string, toList_first, not_le, ge_iff_le]
  constructor
  · rintro ⟨_, e, lt, rfl, rfl, rfl⟩
    refine ⟨M.on_curve e, lt, first _ _, rfl, first _ _, rfl, ?_⟩
    rw [M.canonical (by simp; omega) e, toList_first, toList_first, ← List.take_add,
      List.take_of_length_le (l := List.drop ..) (by simp), List.take_append_drop]
  · rintro ⟨⟨P, rfl⟩, lt, a, rfl, b, rfl, e⟩
    have : (S.point_to_string (M.val P)).length = S.ptLen := by have := congrArg List.length e; simp at this; omega
    simp [e, ← this, M.string_to_point, lt, List.drop_append, List.take_of_length_le, List.drop_of_length_le]

theorem decode_proof_lt {pi Gamma c s} (e : ECVRF_decode_proof S pi = some (Gamma, c, s)) :
    c < 2 ^ (8 * S.cLen) ∧ s < S.q := by
  obtain ⟨-, lt, a, e, -⟩ := M.decode_proof_eq_some.1 e
  exact ⟨by simpa [M.int_to_string.1 e] using M.string_to_int_lt a.toList, lt⟩

theorem validate_key_iff (Y : E) : ECVRF_validate_key S (M.val Y) ↔ S.cofactor • Y ≠ 0 := by
  simp [ECVRF_validate_key, ← M.val_nsmul, ← M.val_zero, M.injective.eq_iff]

end Options.Model

variable {S : ECVRF} {E : Type} [AddCommGroup E] (M : S.Model E) {SK : S.SK} {alpha salt : Bytes}
open Options.Model

theorem ECVRF.Y_eq : S.Y SK = M.val (S.x SK • M.base) := by rw [M.val_nsmul, M.val_base, Y]

include M

/-- The public key is valid unless the secret scalar is zero modulo `q`. -/
theorem validate_key_Y : ECVRF_validate_key S.toOptions (S.Y SK) ↔ ¬S.q ∣ S.x SK := by
  rw [S.Y_eq M, M.validate_key_iff, ← mul_nsmul, Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, M.order, M.prime.dvd_mul,
    or_iff_left M.coprime]

omit M in
/-- The output depends on `cofactor * Gamma` alone. -/
theorem ECVRF_proof_to_hash_eq_some {pi beta} : ECVRF_proof_to_hash S pi = some beta ↔
    ∃ Gamma c s h, ECVRF_decode_proof S.toOptions pi = some (Gamma, c, s) ∧
      S.Hash (S.suite_string ++ [0x03] ++ S.point_to_string (S.cofactor * Gamma) ++ [0x00]) h = beta := by
  simp only [ECVRF_proof_to_hash, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨⟨_, _, _⟩, e, e'⟩ => ⟨_, _, _, _, e, e'⟩, fun ⟨_, _, _, _, e, e'⟩ => ⟨_, e, e'⟩⟩

/-- The proof for the point `H` and the nonce `k`. It fails only where `Gamma` has a shorter string. -/
theorem ECVRF_prove_eq {H : E} {k}
    (hH : S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt) alpha = some (M.val H))
    (hk : S.ECVRF_nonce_generation SK (S.point_to_string (M.val H)) (S.short _) = some k) :
    let Gamma := M.val (S.x SK • H)
    let c := ECVRF_challenge_generation S.toOptions (S.Y SK) (M.val H) Gamma
      (M.val (k.val • M.base)) (M.val (k.val • H))
    ∃ r, ECVRF_prove S SK alpha salt = some r ∧ (r.isSome ↔ (S.point_to_string Gamma).length = S.ptLen) ∧
      ∀ pi ∈ r, ECVRF_decode_proof S.toOptions pi = some (Gamma, c, (k + c * S.x SK) % S.q) := by
  intro Gamma c
  have lt := Nat.mod_lt (k + c * S.x SK) M.prime.pos
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
    (M.fits (pow_mul 2 8 _ ▸ M.challenge_generation_lt ..) : (S.int_to_string c _).isSome)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (M.fits (pow_mul 2 8 _ ▸ lt.trans S.qLen_least.1))
  have e : (((k : ℕ) + (c : ℕ) * (S.x SK : ℕ) : ℤ) mod S.q).val = (k + c * S.x SK) % S.q := by
    rw [val_mod]; norm_cast
  simp only [ECVRF_prove, hH, hk, ← M.val_base, ← M.val_nsmul, Option.bind_eq_bind, Option.bind_some]
  rw [e, ha, hb]
  by_cases h : (S.point_to_string Gamma).length = S.ptLen
  · refine ⟨_, dif_no (by simp [Gamma, h, add_assoc]) .., by simp [h], ?_⟩
    rintro _ ⟨⟩
    exact M.decode_proof_eq_some.2 ⟨⟨_, rfl⟩, lt, a, ha, b, hb, rfl⟩
  · exact ⟨_, dif_yes (by simp [Gamma] at h ⊢; omega) .., by simp [h], nofun⟩

/-- The equations that the verifier checks, in the group. -/
theorem ECVRF_verify_iff {PK pi validate beta}
    (on : ∀ H ∈ S.ECVRF_encode_to_curve (S.encode_to_curve_salt PK salt) alpha, H ∈ Set.range M.val) :
    ECVRF_verify S PK alpha pi validate salt = some beta ↔ ∃ (Y H Gamma : E) (c s : ℕ),
      S.string_to_point PK = some (M.val Y) ∧ (validate → S.cofactor • Y ≠ 0) ∧
      ECVRF_decode_proof S.toOptions pi = some (M.val Gamma, c, s) ∧
      S.ECVRF_encode_to_curve (S.encode_to_curve_salt PK salt) alpha = some (M.val H) ∧
      c = ECVRF_challenge_generation S.toOptions (M.val Y) (M.val H) (M.val Gamma)
        (M.val (s • M.base - c • Y)) (M.val (s • H - c • Gamma)) ∧
      ECVRF_proof_to_hash S pi = some beta := by
  simp only [ECVRF_verify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
    Option.ite_none_right_eq_some, M.val_sub, M.val_nsmul, M.val_base, ← M.validate_key_iff, not_and, not_not]
  constructor
  · rintro ⟨_, hY, v, ⟨_, c, s⟩, hD, _, hH, e⟩
    obtain ⟨Y, rfl⟩ := M.on_curve hY
    obtain ⟨H, rfl⟩ := on _ hH
    obtain ⟨Gamma, rfl⟩ := (M.decode_proof_eq_some.1 hD).1
    exact ⟨Y, H, Gamma, c, s, hY, v, hD, hH, e⟩
  · rintro ⟨Y, H, Gamma, c, s, hY, v, hD, hH, e⟩
    exact ⟨_, hY, v, _, hD, _, hH, e⟩

variable (inG : ∀ H ∈ S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt) alpha, H ∈ M.G)
include inG

private theorem of_prove {pi} (e : ECVRF_prove S SK alpha salt = some (some pi)) : ∃ (H : E) (k : ℕ), S.q • H = 0 ∧
    S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt) alpha = some (M.val H) ∧
    let Gamma := M.val (S.x SK • H)
    let c := ECVRF_challenge_generation S.toOptions (S.Y SK) (M.val H) Gamma (M.val (k • M.base)) (M.val (k • H))
    ECVRF_decode_proof S.toOptions pi = some (Gamma, c, (k + c * S.x SK) % S.q) := by
  rcases hH : S.ECVRF_encode_to_curve _ alpha with _ | H
  · simp [ECVRF_prove, hH] at e
  obtain ⟨H, rfl, h⟩ := M.mem_G.1 (inG _ hH)
  rcases hk : S.ECVRF_nonce_generation SK _ (S.short (M.val H)) with _ | k
  · simp [ECVRF_prove, hH, hk] at e
  obtain ⟨r, e', -, h'⟩ := ECVRF_prove_eq M hH hk
  exact ⟨H, k, h, rfl, h' _ (Option.some.inj (e'.symm.trans e))⟩

/-- The output is the hash of `cofactor * x * H`, whatever the nonce. -/
theorem ECVRF_hash_of_prove {pi} (e : ECVRF_prove S SK alpha salt = some (some pi)) :
    ∃ H ∈ S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt) alpha, ∃ h,
      ECVRF_hash S SK alpha salt = some (some (S.Hash
        (S.suite_string ++ [0x03] ++ S.point_to_string (S.cofactor * (S.x SK * H)) ++ [0x00]) h)) := by
  obtain ⟨H, k, -, hH, hD⟩ := of_prove M inG e
  refine ⟨_, hH, by have := S.sizes; have := S.short (S.cofactor * (S.x SK * M.val H)); simp; omega, ?_⟩
  rw [ECVRF_hash, e, Option.map_some, Option.bind_some, Option.some_inj, ECVRF_proof_to_hash_eq_some]
  exact ⟨_, _, _, _, M.val_nsmul (S.x SK) H ▸ hD, rfl⟩

/-- A proof is accepted, with the value of VRF_hash. -/
theorem ECVRF_verify_prove {pi} {validate : Bool} (v : validate → ¬S.q ∣ S.x SK)
    (e : ECVRF_prove S SK alpha salt = some (some pi)) : ∃ beta, ECVRF_hash S SK alpha salt = some (some beta) ∧
      ECVRF_verify S (S.PK_string SK) alpha pi validate salt = some beta := by
  obtain ⟨_, -, _, e'⟩ := ECVRF_hash_of_prove M inG e
  obtain ⟨H, k, h, hH, hD⟩ := of_prove M inG e
  have key {P : E} (h : S.q • P = 0) (c) : ((k + c * S.x SK) % S.q) • P - c • S.x SK • P = k • P := by
    rw [← nsmul_eq_mod_nsmul _ h, add_nsmul, mul_nsmul', add_sub_cancel_right]
  refine ⟨_, e', (ECVRF_verify_iff M fun H h => Set.image_subset_range _ _ (inG H h)).2 ⟨S.x SK • M.base, H, _, _, _,
    by rw [ECVRF.PK_string, S.Y_eq M, M.string_to_point], fun h => ?_, hD, hH, ?_, by simpa [ECVRF_hash, e] using e'⟩⟩
  · rw [← M.validate_key_iff, ← S.Y_eq M]; exact (validate_key_Y M).2 (v h)
  · rw [key h, key (M.order ▸ addOrderOf_nsmul_eq_zero _), ← S.Y_eq M]

omit M inG in
/-- Proving ends unless the generation of the nonce for `H` does not. -/
theorem ECVRF_prove_eq_none : ECVRF_prove S SK alpha salt = none ↔
    ∃ H ∈ S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt) alpha,
      S.ECVRF_nonce_generation SK (S.point_to_string H) (S.short H) = none := by
  simp only [ECVRF_prove]
  split
  · rename_i H e
    simp only [e, Option.mem_def, Option.some.injEq, exists_eq_left']
    cases S.ECVRF_nonce_generation ..
    · simp
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · split <;> simp
    · simp
  · rename_i e; simpa using fun H h => absurd h (e H)

omit M inG in
/-- 7.7: the input enters through `H` alone. -/
theorem factorsThrough_H :
    (ECVRF_prove S SK · salt).FactorsThrough
      (S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) salt)) ∧
    ∀ PK pi v, (ECVRF_verify S PK · pi v salt).FactorsThrough
      (S.ECVRF_encode_to_curve (S.encode_to_curve_salt PK salt)) :=
  ⟨fun _ _ e => by simp only [ECVRF_prove, e], fun _ _ _ _ _ e => by simp only [ECVRF_verify, e]⟩

omit inG in
/-- 7.1.1, 7.1.3: without validation, the identity is a key under which the output does not depend on the input. -/
theorem ECVRF_verify_identity (l : (S.point_to_string S.identity).length = S.ptLen) {H : E}
    (hH : S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.point_to_string S.identity) salt) alpha = some (M.val H)) :
    ∃ pi h, ECVRF_verify S (S.point_to_string S.identity) alpha pi false salt =
      some (S.Hash (S.suite_string ++ [0x03] ++ S.point_to_string S.identity ++ [0x00]) h) := by
  rw [← M.val_zero] at *
  let c := ECVRF_challenge_generation S.toOptions (M.val 0) (M.val H) (M.val 0) (M.val 0) (M.val 0)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
    (M.fits (pow_mul 2 8 _ ▸ M.challenge_generation_lt ..) : (S.int_to_string c _).isSome)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (M.fits (a := 0) (len := S.qLen) (by positivity))
  let pi := Rfc8017.octets _ (S.point_to_string (M.val 0) ++ a.toList ++ b.toList)
    (show _ = S.ptLen + S.cLen + S.qLen by simp [l, add_assoc])
  have hD : ECVRF_decode_proof S.toOptions pi = _ := M.decode_proof_eq_some.2 ⟨⟨0, rfl⟩, M.prime.pos, a, ha, b, hb, rfl⟩
  refine ⟨_, by have := S.sizes; simp; omega, (ECVRF_verify_iff M fun _ e => ⟨H, Option.some.inj (hH ▸ e)⟩).2
    ⟨0, H, 0, c, 0, M.string_to_point 0, nofun, hD, hH, by simp [c], ECVRF_proof_to_hash_eq_some.2 ⟨_, _, _, ?_, hD, ?_⟩⟩⟩
  · have := S.sizes; have := S.short (S.cofactor * M.val 0); simp; omega
  · simp only [← M.val_nsmul, nsmul_zero]

end Standards.Rfc9381
