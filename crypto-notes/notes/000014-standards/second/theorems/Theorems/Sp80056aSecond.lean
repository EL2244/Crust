import Theorems.Sp80056aSecond.Groups

/-! # SP 800-56A, second text: the processes in the words of the steps, the schemes and the tables -/
namespace Standards.Sp80056aSecond
open Real Party Subcategory Sp80056c

/-! ## 5.6 Key pairs -/

theorem firstValue_eq_some {α : Type} {f : ℕ → Option α} {i a} :
    firstValue f i = some a ↔ ∃ j ≥ i, f j = some a ∧ ∀ k, i ≤ k → k < j → f k = none := by
  refine ⟨firstValue.partial_correctness f (fun i a => ∃ j ≥ i, f j = some a ∧ ∀ k, i ≤ k → k < j → f k = none)
    (fun g ih i a h => ?_) i a, fun ⟨j, le, e, skip⟩ => ?_⟩
  · split at h
    · exact ⟨i, le_rfl, by simp_all, by omega⟩
    · obtain ⟨j, _, e, skip⟩ := ih _ _ h
      exact ⟨j, by omega, e, fun k _ _ => if z : k = i then z ▸ ‹_› else skip k (by omega) ‹_›⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    clear ‹∃ _, _› le
    induction n generalizing i with
    | zero => rw [firstValue, show f i = _ from e]
    | succ n ih =>
      rw [firstValue, skip i le_rfl (by omega)]
      exact ih (by rwa [Nat.add_right_comm]) fun k _ _ => skip k (by omega) (by omega)

namespace Setting
variable {S : Setting} {N : ℕ}

theorem extraBits_some (b : Vector Bool (N + 64)) (h) :
    S.extraBits N (some b) h = .ok (S.pair (bitsToInteger b % (S.M N - 1) + 1)) := rfl

theorem extraBits_valid {draw h x y} (e : S.extraBits N draw h = .ok (x, y)) :
    S.ValidPrivate N x ∧ y = S.smul x S.base := by
  obtain _ | b := draw
  · cases e
  · have : 2 ≤ S.M N := le_min (Nat.pow_le_pow_right (n := 2) two_pos h.1) h.2
    have := Nat.mod_lt (bitsToInteger b) (by omega : 0 < S.M N - 1)
    cases extraBits_some b h ▸ e
    exact ⟨⟨by omega, by omega⟩, rfl⟩

/-- The key is one more than the first draw, and all earlier draws are greater than `M - 2`. -/
theorem candidates_ok {draws x y} : S.candidates N draws = some (.ok (x, y)) ↔ S.ValidPrivate N x ∧ y = S.smul x S.base ∧
    ∃ j b, draws j = some b ∧ x = bitsToInteger b + 1 ∧
      ∀ k < j, ∃ b, draws k = some b ∧ (bitsToInteger b : ℤ) > S.M N - 2 := by
  have skip (d : Draw N) : (match d with
      | none => some (.error .random)
      | some b => if bitsToInteger b + 1 < S.M N then some (.ok (S.pair (bitsToInteger b + 1))) else none :
        Option (Except Error _)) = none ↔ ∃ b, d = some b ∧ (bitsToInteger b : ℤ) > S.M N - 2 := by
    cases d <;> simp; omega
  simp only [candidates, firstValue_eq_some, ge_iff_le, zero_le, true_and, forall_const]
  refine ⟨fun ⟨j, e, h⟩ => ?_, fun ⟨v, e, j, b, d, x, h⟩ =>
    ⟨j, by subst x e; simp [d, v.2, pair], fun k hk => (skip _).2 (h k hk)⟩⟩
  split at e
  · cases e
  · simp only [Option.ite_none_right_eq_some, pair, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨lt, rfl, rfl⟩ := e
    exact ⟨⟨by omega, lt⟩, rfl, j, _, ‹_›, rfl, fun k hk => (skip _).1 (h k hk)⟩

/-- A generated public key is valid. -/
theorem Model.generated {A : Type} [AddCommGroup A] (m : S.Model A) {c Q x} (hx : S.ValidPrivate N x)
    (hc : S.read c = some Q) (h : Pair.Consistent ⟨x, Q⟩) : S.validate .full c = .ok Q :=
  m.validate_full.2 ⟨hc, x, hx.1, hx.2.trans_le (min_le_right ..), m.element_eq h⟩

theorem M_len (S : Setting) : S.M (len S.order) = S.order := min_eq_right (len_le_iff.1 le_rfl).le

theorem validPrivate_iff {x : ℕ} : S.ValidPrivate N x ↔ x ∈ Set.Icc 1 (min (2 ^ N - 1) (S.order - 1)) := by
  simp only [ValidPrivate, M, Set.mem_Icc]; omega

theorem validate_part {c Q} : S.validate .part c = .ok Q ↔ S.read c = some Q := by
  cases e : S.read c <;> simp [validate, e, orElse, bind, Except.bind]

theorem validate_full {c Q} :
    S.validate .full c = .ok Q ↔ S.read c = some Q ∧ S.smul S.order (S.element Q) = S.zero := by
  cases e : S.read c <;> simp [validate, e, orElse, bind, Except.bind]
  split <;> simp <;> rintro rfl <;> simp_all

end Setting

namespace FFC
variable {D : FFC} {N s : ℕ}

theorem SafeChoice.admits (h : D.SafeChoice N s) : D.Admits N s := by
  obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 h.1
  exact ⟨by simp [strength, e], h.2⟩

theorem SizedChoice.admits (h : D.SizedChoice N s) (safe : ¬(ffc D).Listed) : D.Admits N s := by
  obtain ⟨size, rfl, rfl⟩ := h
  refine ⟨by simp [strength, Option.not_isSome_iff_eq_none.1 safe, size, upTo], ?_, le_rfl⟩
  simp [sizes] at size; omega

theorem partialValidation_iff (h) {y z} : D.partialValidation h y = .ok z ↔ y = z.val ∧ 2 ≤ y ∧ y ≤ D.p - 2 :=
  Setting.validate_part.trans read_eq_some

theorem pow_eq_one {z : GF D.p} {k} (h : 2 ≤ z.val) : z ^ k = 1 ↔ 1 = z.val ^ k % D.p := by
  have : (1 : GF D.p).val = 1 := Nat.mod_eq_of_lt (h.trans_lt z.val_lt).le
  rw [← GF.val_pow, ← this, eq_comm]
  exact ⟨congrArg _, GF.ext⟩

theorem fullValidation_iff {y z} :
    D.fullValidation y = .ok z ↔ y = z.val ∧ (2 ≤ y ∧ y ≤ D.p - 2) ∧ 1 = z.val ^ D.q % D.p := by
  rw [fullValidation, Setting.validate_full, read_eq_some, ← and_assoc (c := 1 = _)]
  exact and_congr_right fun h => pow_eq_one (z := z) (by omega)

/-- Footnote 22. -/
theorem pow_eq_one_iff_isSquare {p q y : ℕ} [Fact p.Prime] (e : p = 2 * q + 1) (hy : (y : ZMod p) ≠ 0) :
    (y : ZMod p) ^ q = 1 ↔ IsSquare (y : ZMod p) := by
  rw [ZMod.euler_criterion p hy, show p / 2 = q by omega]

/-- The last steps of the FFC primitives. -/
def output (D : FFC) (z : ℕ) (h : z < D.p) : Except Error (ffc D).Secret :=
  if z ≤ 1 ∨ z = D.p - 1 then .error .degenerate else .ok (elementToBytes ⟨z, h⟩)

theorem secret_eq (z : GF D.p) : (ffc D).secret z = D.output z.val z.val_lt := by
  have := z.val_lt
  cases e : D.proper z with
  | none =>
    have : ¬(2 ≤ z.val ∧ z.val + 2 ≤ D.p) := fun h => by simp [proper_eq_some.2 ⟨rfl, h⟩] at e
    rw [output, if_yes (by omega), Setting.secret, show (ffc D).key? z = _ from e]; rfl
  | some y =>
    obtain ⟨rfl, _⟩ := proper_eq_some.1 e
    rw [output, if_no (by omega), Setting.secret, show (ffc D).key? z = _ from e]; rfl

theorem DH_eq (x : ℕ) (y : GF D.p) : D.DH x y = D.output (y.val ^ x % D.p) (Nat.mod_lt _ (NeZero.pos _)) := by
  simp [DH, Setting.DH, secret_eq, GF.val_pow]

theorem MQV_eq (x_A r_A : ℕ) (y_B t_A t_B : GF D.p) :
    let w := ⌈1 / 2 * logb 2 D.q⌉₊
    let T_A := t_A.val % 2 ^ w + 2 ^ w
    let S_A := (r_A + T_A * x_A) % D.q
    let T_B := t_B.val % 2 ^ w + 2 ^ w
    D.MQV x_A y_B ⟨r_A, t_A⟩ t_B = D.output ((t_B.val * y_B.val ^ T_B) ^ S_A % D.p) (Nat.mod_lt _ (NeZero.pos _)) := by
  simp only [MQV, Setting.MQV, secret_eq, GF.val_pow, Setting.implicitKey, Setting.implicitSecret, Setting.associate,
    GF.val_mul, ← w_eq, id, one_mul, val_mod, Nat.mul_mod_mod, ← Nat.pow_mod]
  norm_cast

end FFC

namespace ECC
variable {K : Fq} {D : Domain K}

theorem coordinate?_prime {p : ℕ} [NeZero p] {x : ℤ} : (coordinate? (.prime p) x).isSome ↔ 0 ≤ x ∧ x ≤ p - 1 := by
  simp only [Option.isSome_iff_exists, coordinate?, residue?_eq_some]
  exact ⟨fun ⟨z, e⟩ => by have := z.val_lt; omega, fun h => ⟨⟨x.toNat, by omega⟩, (Int.toNat_of_nonneg h.1).symm⟩⟩

theorem coordinate?_binary {m r odd} {x : Bits} {α : GF2 m r} :
    coordinate? (.binary m r odd) x = some α ↔ x = (bitsMsb α).toList := by
  simp only [coordinate?, Option.dite_none_right_eq_some, GF2.ofNat?_eq_some]
  refine ⟨fun ⟨h, e⟩ => ?_, fun e => ⟨by simp [e], ?_⟩⟩
  · have := (bitsEquiv m).injective (a₂ := bitsMsb α) (Fin.ext (e.trans (bitsToInteger_bitsMsb α).symm))
    simp [← this, ← h]
  · exact (congrArg _ (Vector.toList_inj.1 (by simp [e]))).trans (bitsToInteger_bitsMsb α)

theorem partialValidation_iff {c Q} : partialValidation D c = .ok Q ↔
    ∃ x y, c = some (x, y) ∧ (coordinate? K x = some Q.1 ∧ coordinate? K y = some Q.2) ∧ D.OnCurve (some Q) := by
  refine Setting.validate_part.trans ?_
  simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨(x, y), a, _, b, _, c, d, e⟩ => e ▸ ⟨x, y, a, ⟨b, c⟩, d⟩, fun ⟨x, y, a, ⟨b, c⟩, d⟩ => ⟨(x, y), a, _, b, _, c, d, rfl⟩⟩

theorem fullValidation_iff {c Q} :
    fullValidation D c = .ok Q ↔ partialValidation D c = .ok Q ∧ D.mul D.n (some Q) = none := by
  rw [fullValidation, partialValidation, Setting.validate_full, Setting.validate_part]

/-- The last steps of the ECC primitives. -/
def output : Point K → Except Error (ecc D).Secret
  | none => .error .degenerate
  | some (x_P, _) => .ok (elementToBytes (elementToInteger x_P))

theorem secret_eq (P : Point K) : (ecc D).secret P = output P := by cases P <;> rfl

theorem CDH_eq (d : ℕ) (Q : K × K) : CDH D d Q = output (D.mul (D.h * d) (some Q)) := secret_eq _

theorem avf_eq (Q : K × K) :
    let f := ⌈logb 2 D.n⌉₊
    avf D Q = (elementToInteger Q.1).val % 2 ^ ceilDiv f 2 + 2 ^ ceilDiv f 2 := by
  simp only [avf, Setting.associate, ← half_f_eq, val_mod]
  norm_cast

theorem MQV_eq (d_s d_e : ℕ) (Q_sB Q_eA Q_eB : K × K) :
    let implicitsig := (d_e + avf D Q_eA * d_s) % D.n
    MQV D d_s Q_sB ⟨d_e, Q_eA⟩ Q_eB =
      output (D.mul (D.h * implicitsig) (D.add (some Q_eB) (D.mul (avf D Q_eB) (some Q_sB)))) :=
  secret_eq _

end ECC

/-! ## 5.9 Key confirmation -/

/-- 5.9.1 and 5.9.2: where key confirmation may be added. -/
theorem allowed_iff (c : Subcategory) :
    ((Direction.from U).Allowed c ↔ c ∈ [C2e2s, C1e2s, C0e2s]) ∧
    ((Direction.from V).Allowed c ↔ c ∈ [C2e2s, C1e2s, C0e2s, C1e1s]) ∧
    (Direction.both.Allowed c ↔ c ∈ [C2e2s, C1e2s, C0e2s]) := by
  unfold Direction.Allowed; cases c <;> decide

theorem message_strings :
    message_string (.from U) U = ascii "KC_1_U".toList ∧ message_string (.from V) V = ascii "KC_1_V".toList ∧
    message_string .both U = ascii "KC_2_U".toList ∧ message_string .both V = ascii "KC_2_V".toList := by
  decide +kernel

theorem MacData_eq (d ID E Text P) : MacData d ID E Text P =
    message_string d P ++ ID P ++ ID P.other ++ E P ++ E P.other ++ bits (Text P) := by simp [MacData]

theorem MacKey_append_KeyData (C : Confirmation) {n} (X : Vector Bool (C.μ + n)) : C.MacKey X ++ C.KeyData X = X := by
  ext i hi
  simp only [Confirmation.MacKey, Confirmation.KeyData, Vector.getElem_append, Vector.getElem_ofFn]
  split <;> simp; congr; omega

theorem accept_eq_ok {C : Confirmation} {d n} {X : Vector Bool (C.μ + n)} {E A tag Y} : C.accept d X E A tag = .ok Y ↔
    Y = C.KeyData X ∧ ∀ h, C.mac.Verifies C.MacTagBits (C.MacKey X) (MacData d C.ID E C.Text A.other) (tag h) := by
  unfold Confirmation.accept
  split
  · exact ⟨fun e => ⟨(Except.ok.inj e).symm, ‹_›⟩, fun e => congrArg _ e.1.symm⟩
  · exact ⟨nofun, fun e => absurd e.2 ‹_›⟩

/-- 5.4: party U gives a nonce in the C(0e, 2s) schemes, and party V if it is a recipient without an ephemeral key. -/
theorem givesNonce_iff {c d} (h : d.Allowed c) :
    (givesNonce c d U ↔ c = C0e2s) ∧ (givesNonce c d V ↔ c ∈ [C1e2s, C0e2s] ∧ d.provides U) := by
  have := h U
  rcases d with _ | (_ | _) | _ <;> cases c <;> revert this <;> decide

/-- A recipient always contributes ephemeral data. -/
theorem recipient_contributes (c d) (P : Party) (h : d.provides P.other) : c.ephemeral P ∨ givesNonce c d P := by
  simp [givesNonce, h]

section
variable {S : Setting} {c : Subcategory} {d : Direction} {P : Party} (k : c.ephemeral P → S.Key) (n : givesNonce c d P → Bits)

theorem ephemData_key (h) : ephemData k n = S.EphemPubKey (k h) := dif_yes h ..

theorem ephemData_nonce (h) : ephemData k n = n h := by
  have : ¬c.ephemeral P := by simp [givesNonce] at h; simp [h]
  simp [ephemData, this, h]

theorem ephemData_null (h : ¬c.ephemeral P) (h' : ¬givesNonce c d P) : ephemData k n = [] := by simp [ephemData, h, h']

end

/-- What a party's `EphemData` is. -/
inductive Datum
  | EphemPubKey | Nonce | Null
  deriving DecidableEq

def datum (c : Subcategory) (d : Direction) (P : Party) : Datum :=
  if c.ephemeral P then .EphemPubKey else if givesNonce c d P then .Nonce else .Null

theorem ephemData_datum {S : Setting} {c d P} (k : c.ephemeral P → S.Key) (n : givesNonce c d P → Bits) :
    match datum c d P with
    | .EphemPubKey => ∃ h, ephemData k n = S.EphemPubKey (k h)
    | .Nonce => ∃ h, ephemData k n = n h
    | .Null => ephemData k n = [] := by
  unfold datum; split_ifs with a b
  exacts [⟨a, ephemData_key k n a⟩, ⟨b, ephemData_nonce k n b⟩, ephemData_null k n a b]

open Datum in
/-- `EphemData_U` and `EphemData_V` in 6.1.1.5, 6.2.1.5, 6.2.2.3 and 6.3.3. -/
theorem data : [(C2e2s, .from U), (C2e2s, .from V), (C2e2s, .both), (C1e2s, .from U), (C1e2s, .from V), (C1e2s, .both),
      (C1e1s, .from V), (C0e2s, .from U), (C0e2s, .from V), (C0e2s, .both)].map (fun (c, d) => (datum c d U, datum c d V)) =
    [(EphemPubKey, EphemPubKey), (EphemPubKey, EphemPubKey), (EphemPubKey, EphemPubKey), (EphemPubKey, Nonce),
      (EphemPubKey, Null), (EphemPubKey, Nonce), (EphemPubKey, Null), (Nonce, Nonce), (Nonce, Null), (Nonce, Nonce)] := rfl

theorem EphemPubKey_ffc (D : FFC) (t : GF D.p) : (ffc D).EphemPubKey t = bits (elementToBytes (size := D.p) t) :=
  List.append_nil _

theorem EphemPubKey_ecc {K : Fq} (D : Domain K) (x y : K) : (ecc D).EphemPubKey (x, y) =
    bits (elementToBytes (elementToInteger x)) ++ bits (elementToBytes (elementToInteger y)) := by
  simp [Setting.EphemPubKey]

/-- 5.9.3: a key of 512 bits is no longer than an input block. -/
theorem key_le_block (hash : ApprovedHash) : 512 ≤ 8 * hash.B := by have := hash.sizes; omega

theorem length_tag {M : MAC} {t K X Y} (h : t ≤ M.MacOutputBits) (e : M.tag t K X = some Y) : Y.length = t := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [T_eq, h]

/-! ## 6 Schemes -/

variable {S : Setting} {A : Party}

/-- `Z_e || Z_s`, with `Z_s` computed first. -/
def hybrid (Z_e Z_s : Except Error S.Secret) : Except Error Bytes := do
  let s ← Z_s
  let e ← Z_e
  pure (e.toList ++ s.toList)

def single (Z : Except Error S.Secret) : Except Error Bytes := Z.map (·.toList)

theorem both {c : Subcategory} (h : c.j = 2) (P) : c.static P := by cases P <;> simp [static, h]
theorem each {c : Subcategory} (h : c.i = 2) (P) : c.ephemeral P := by cases P <;> simp [ephemeral, h]

theorem hybrid_eq (e s : Except Error S.Secret) :
    (s.map (·.toList) >>= fun s => e.map (·.toList) >>= fun e => pure (e ++ s)) = hybrid e s := by
  cases e <;> cases s <;> rfl

theorem single_e (e : Except Error S.Secret) : (e.map (·.toList) >>= fun e => pure (e ++ [])) = single e := by
  cases e <;> simp [single, Except.map, bind, Except.bind, pure, Except.pure]

theorem single_s (s : Except Error S.Secret) : (s.map (·.toList) >>= fun s => pure ([] ++ s)) = single s := by
  cases s <;> rfl

abbrev Own (S : Setting) (c : Subcategory) (A : Party) := Keys c A (Pair S) (Pair S)
abbrev Peer (S : Setting) (c : Subcategory) (A : Party) := Keys c A.other S.Key S.Key

/-- Tables 9 and 10. -/
theorem Z_C2e2s_DH (o : Own S C2e2s A) (p : Peer S C2e2s A) : Scheme.Z {sub := C2e2s, primitive := .DH} o p =
    hybrid (S.DH (o.ephemeral (each rfl _)).secret (p.ephemeral (each rfl _)))
      (S.DH (o.static (both rfl _)).secret (p.static (both rfl _))) := by cases A <;> exact hybrid_eq ..

/-- Tables 11 and 12. -/
theorem Z_C2e2s_MQV (o : Own S C2e2s A) (p : Peer S C2e2s A) : Scheme.Z {sub := C2e2s, primitive := .MQV} o p =
    single (S.MQV (o.static (both rfl _)).secret (p.static (both rfl _)) (o.ephemeral (each rfl _))
      (p.ephemeral (each rfl _))) := by cases A <;> rfl

/-- Tables 13 and 14. -/
theorem Z_C2e0s (o : Own S C2e0s A) (p : Peer S C2e0s A) : Scheme.Z {sub := C2e0s, primitive := .DH} o p =
    single (S.DH (o.ephemeral (each rfl _)).secret (p.ephemeral (each rfl _))) := by cases A <;> exact single_e _

/-- Tables 15 and 16. -/
theorem Z_C1e2s_DH_U (o : Own S C1e2s U) (p : Peer S C1e2s U) : Scheme.Z {sub := C1e2s, primitive := .DH} o p =
    hybrid (S.DH (o.ephemeral rfl).secret (p.static rfl)) (S.DH (o.static rfl).secret (p.static rfl)) := hybrid_eq ..

theorem Z_C1e2s_DH_V (o : Own S C1e2s V) (p : Peer S C1e2s V) : Scheme.Z {sub := C1e2s, primitive := .DH} o p =
    hybrid (S.DH (o.static rfl).secret (p.ephemeral rfl)) (S.DH (o.static rfl).secret (p.static rfl)) := hybrid_eq ..

/-- Tables 17 and 18. -/
theorem Z_C1e2s_MQV_U (o : Own S C1e2s U) (p : Peer S C1e2s U) : Scheme.Z {sub := C1e2s, primitive := .MQV} o p =
    single (S.MQV (o.static rfl).secret (p.static rfl) (o.ephemeral rfl) (p.static rfl)) := rfl

theorem Z_C1e2s_MQV_V (o : Own S C1e2s V) (p : Peer S C1e2s V) : Scheme.Z {sub := C1e2s, primitive := .MQV} o p =
    single (S.MQV (o.static rfl).secret (p.static rfl) (o.static rfl) (p.ephemeral rfl)) := rfl

/-- Tables 19 and 20. -/
theorem Z_C1e1s_U (o : Own S C1e1s U) (p : Peer S C1e1s U) : Scheme.Z {sub := C1e1s, primitive := .DH} o p =
    single (S.DH (o.ephemeral rfl).secret (p.static rfl)) := single_e _

theorem Z_C1e1s_V (o : Own S C1e1s V) (p : Peer S C1e1s V) : Scheme.Z {sub := C1e1s, primitive := .DH} o p =
    single (S.DH (o.static rfl).secret (p.ephemeral rfl)) := single_e _

/-- Tables 21 and 22. -/
theorem Z_C0e2s (o : Own S C0e2s A) (p : Peer S C0e2s A) : Scheme.Z {sub := C0e2s, primitive := .DH} o p =
    single (S.DH (o.static (both rfl _)).secret (p.static (both rfl _))) := by cases A <;> exact single_s _

/-- Table 8: MQV serves the subcategories C(2e, 2s) and C(1e, 2s). -/
theorem listed_iff (c : Subcategory) : (1 ≤ c.i ∧ ∀ P, c.static P) ↔ c ∈ [C2e2s, C1e2s] := by cases c <;> decide

section
variable {σ : Scheme} {P : Party}

def Keys.public (k : Own S σ.sub P) : Keys σ.sub P S.Key S.Key :=
  ⟨fun h => (k.static h).key, fun h => (k.ephemeral h).key⟩

def Keys.Consistent (k : Own S σ.sub P) : Prop :=
  (∀ h, (k.static h).Consistent) ∧ ∀ h, (k.ephemeral h).Consistent

theorem Keys.second_public (k : Own S σ.sub P) : k.public.second = k.second.key := by
  unfold second; split <;> rfl

theorem Keys.Consistent.second {k : Own S σ.sub P} (h : k.Consistent) : k.second.Consistent := by
  unfold Keys.second; split <;> [exact h.2 _; exact h.1 _]

variable {G : Type} [AddCommGroup G] (m : S.Model G)
include m

/-- In every scheme the two parties compute the same shared secret, or both give the same error. -/
theorem Z_agree {u : Own S σ.sub U} {v : Own S σ.sub V} (hu : u.Consistent) (hv : v.Consistent) :
    σ.Z u v.public = σ.Z v u.public := by
  have a : Keys.second (P := U.other) v.public = v.second.key := v.second_public
  have b : Keys.second (P := V.other) u.public = u.second.key := u.second_public
  simp only [Scheme.Z, a, b, m.DH_comm hu.second hv.second]
  split
  · exact congrArg _ (m.MQV_comm (hu.1 _) hu.second (hv.1 _) hv.second)
  · by_cases h : σ.sub.static U ∧ σ.sub.static U.other
    · rw [dif_yes h, dif_yes (c := σ.sub.static V ∧ σ.sub.static V.other) h.symm]
      exact congrArg (Except.map _ · >>= _) (m.DH_comm (hu.1 _) (hv.1 _))
    · rw [dif_no h, dif_no (c := σ.sub.static V ∧ σ.sub.static V.other) (mt And.symm h)]

omit m in
/-- Party A has received what the other party has sent. -/
def View.Hears {d} (a : View S σ.sub d A) (keys : Own S σ.sub A.other)
    (nonce : givesNonce σ.sub d A.other → Bits) : Prop :=
  a.peer.static = keys.public.static ∧ (∀ h, ∃ c, a.peer.ephemeral h = some c ∧ S.read c = some (keys.ephemeral h).key) ∧
    ∀ h, a.peerNonce h = some (nonce h)

omit m in
theorem provided_eq_ok {α : Type} {p : Bool} {x : p → Except Error α} {y} : provided p x = .ok y ↔ ∀ h, x h = .ok (y h) := by
  unfold provided
  split
  · cases e : x ‹_› <;> simp_all [Except.map, funext_iff]
  · simp_all [funext_iff]

omit m in
theorem actions_eq_ok {L} {t : Terms S σ L} {a : View S σ.sub t.direction A} {keys nonce r} (h : a.Hears keys nonce)
    (e : actions S σ t A a = .ok r) : ∃ Z, σ.Z a.own keys.public = .ok Z ∧ t.kdm Z r.2 = some r.1 ∧
      r.2 = fun P => if P = A then ephemData a.own.public.ephemeral a.nonce else ephemData keys.public.ephemeral nonce := by
  have bind {α β : Type} {x : Except Error α} {f : α → Except Error β} {b} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
    cases x <;> simp [bind, Except.bind]
  have orElse {α : Type} {e} {x : Option α} {a} : orElse e x = .ok a ↔ x = some a := by cases x <;> simp [orElse]
  simp only [actions, bind, provided_eq_ok, orElse] at e
  obtain ⟨key, hk, n, hn, Z, hZ, DKM, hD, e⟩ := e
  obtain rfl : key = keys.public.ephemeral := funext fun p => by
    obtain ⟨c, hc, v⟩ := hk p
    obtain ⟨c', hc', r⟩ := h.2.1 p
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    have : S.read c = some (key p) := by
      cases e : t.validation <;> rw [e] at v
      exacts [(Setting.validate_full.1 v).1, Setting.validate_part.1 v]
    exact Option.some.inj (this.symm.trans r)
  obtain rfl : n = nonce := funext fun p => Option.some.inj ((hn p).symm.trans (h.2.2 p))
  cases e
  exact ⟨Z, by rwa [h.1] at hZ, hD, rfl⟩

/-- Parties that hear each other derive the same keying material from the same ephemeral data. -/
theorem actions_agree {L} {t : Terms S σ L} {u v ru rv} (hu : u.own.Consistent) (hv : v.own.Consistent)
    (uv : u.Hears v.own v.nonce) (vu : v.Hears u.own u.nonce)
    (eu : actions S σ t U u = .ok ru) (ev : actions S σ t V v = .ok rv) : ru = rv := by
  obtain ⟨Z, a, b, c⟩ := actions_eq_ok uv eu
  obtain ⟨Z', a', b', c'⟩ := actions_eq_ok vu ev
  obtain rfl : Z = Z' := Except.ok.inj (a.symm.trans ((Z_agree m hu hv).trans a'))
  have : ru.2 = rv.2 := by rw [c, c']; funext P; cases P <;> rfl
  exact Prod.ext (Option.some.inj (b.symm.trans (this ▸ b'))) this

end

/-- Table 23, column KC: the parties that can be recipients. -/
theorem recipients (c : Subcategory) (A : Party) : (∃ d : Direction, d.Allowed c ∧ d.provides A.other) ↔ c.static A.other :=
  ⟨fun ⟨_, h, p⟩ => h _ p, fun h => ⟨.from _, fun _ e => of_decide_eq_true e ▸ h, decide_eq_true rfl⟩⟩

end Standards.Sp80056aSecond
