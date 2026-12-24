import Standards.Rfc9474Second
import Theorems.Rfc8017
import Mathlib.Data.Nat.Digits.Lemmas

/-! RFC 9474 in Mathlib's ring `ZMod n`, and the proofs that the definitions which run compute the same. -/
namespace Standards.Rfc9474Second.Mathematics
open Rfc8017 GF

/-! ## Notation -/

theorem size_eq (β n : ℕ) (h) : size β n h = (Nat.digits β n).length := by
  fun_induction size β n h with
  | case1 => simp
  | case2 n hn ih => rw [Nat.digits_def' h (by omega), List.length_cons, ih]

/-- 3: the least number of digits that represent `n`. -/
theorem size_le_iff {β n k : ℕ} {h} : size β n h ≤ k ↔ n < β ^ k := by rw [size_eq, Nat.digits_length_le_iff h]

theorem bezout_spec (x y : ℕ) : (bezout x y).1 * x + (bezout x y).2 * y = x.gcd y := by
  fun_induction bezout x y with
  | case1 => simp
  | case2 x y _ s t e ih =>
    rw [e] at ih
    rw [Nat.gcd_rec, ← ih, Int.natCast_mod, Int.emod_def]; push_cast; ring

variable {n : ℕ} [NeZero n]

theorem toZMod_residue (X : Bytes) : toZMod (residue n X) = OS2IP X := toZMod_ofNat _

omit [NeZero n] in
theorem OS2IP_octets (x : GF n) : OS2IP (octets x) = x.val := natOfBytesBE_bytesBE _

omit [NeZero n] in
theorem octets_eq_iff {x : GF n} {X} : octets x = X ↔ OS2IP X.toList = (toZMod x).val := by
  rw [toZMod, ZMod.val_cast_of_lt x.val_lt]
  exact ⟨fun e => e ▸ OS2IP_octets x, fun e => Vector.toList_inj.1 (OS2IP_inj (by simp) ((OS2IP_octets x).trans e.symm))⟩

theorem toZMod_one : toZMod (1 : GF n) = 1 := by exact_mod_cast toZMod_ofNat (p := n) 1

theorem inv_eq (u : UnitMod n) : toZMod u.val * toZMod u.inv = 1 := by rw [← toZMod_mul, u.val_inv, toZMod_one]

theorem unit?_eq_some {x : GF n} {u} : unit? x = some u ↔ u.val = x := by
  refine ⟨fun e => by unfold unit? at e; dsimp only at e; split at e <;> cases e; rfl, ?_⟩
  rintro rfl
  have co : u.val.val.Coprime n := (ZMod.isUnit_iff_coprime ..).1 (.of_mul_eq_one _ (inv_eq u))
  have : toZMod u.val * toZMod ((bezout u.val.val n).1 mod n : GF n) = 1 := by
    have := congrArg (Int.cast (R := ZMod n)) (bezout_spec u.val.val n)
    have e := congrArg (Int.cast (R := ZMod n)) (coe_mod (bezout u.val.val n).1 n)
    simp only [co.gcd_eq_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero,
      Nat.cast_one, Int.cast_one, ZMod.intCast_mod] at this e
    rw [mul_comm, ← this, ← e]; rfl
  have e : ((bezout u.val.val n).1 mod n : GF n) = u.inv :=
    toZMod_injective (left_inv_eq_right_inv (mul_comm (toZMod u.val) _ ▸ this) (inv_eq u))
  simp only [unit?, e, u.val_inv, dite_true]

/-- 3: `inverse_mod` succeeds on the units. -/
theorem exists_unit {x : GF n} : (∃ u : UnitMod n, u.val = x) ↔ IsUnit (toZMod x) :=
  ⟨fun ⟨u, e⟩ => e ▸ .of_mul_eq_one _ (inv_eq u), fun h => let ⟨y, e⟩ := h.exists_right_inv
    ⟨⟨x, ofZMod y, toZMod_injective (by rw [toZMod_mul, toZMod_ofZMod, e, toZMod_one])⟩, rfl⟩⟩

theorem slice_eq (x : Bytes) (i j : ℕ) : slice x i j = (x.take (j + 1)).drop i := by
  have (k : ℕ) : (x.zipIdx k).filterMap (fun (b, o) => if i ≤ o ∧ o ≤ j then some b else none) =
      (x.take (j + 1 - k)).drop (i - k) := by
    induction x generalizing k with
    | nil => simp
    | cons b x ih =>
      rw [List.zipIdx_cons, List.filterMap_cons, ih]
      rcases e : j + 1 - k with _ | a
      · simp [show j - k = 0 by omega, show ¬k ≤ j by omega]
      rcases e' : i - k with _ | c
      · simp [show j - k = a by omega, show k ≤ j by omega, show i ≤ k by omega, show i - (k + 1) = 0 by omega]
      · simp [show j - k = a by omega, show ¬i ≤ k by omega, show i - (k + 1) = c by omega]
  exact this 0

/-! ## The protocol -/

theorem orError_eq_ok {α : Type} {e} {x : Option α} {a} : orError e x = .ok a ↔ x = some a := by
  cases x <;> simp [orError]

theorem bind_eq_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

variable {O : Options} {pk : PublicKey}

/-- 4.2: the encoded message `m` is a unit, `inv` is the inverse of `r`, and `blinded` represents `m r^e`. -/
def Blinds (O : Options) (pk : PublicKey) (msg : Bytes) (salt : RBG O.saltLen) (r inv : ZMod pk.n) (blinded : Bytes) :
    Prop :=
  ∃ m ∈ (EMSA_PSS_ENCODE O.Hash O.MGF O.saltLen msg (size 2 pk.n - 1) salt O.fits).map (OS2IP ·.toList),
    IsUnit (m : ZMod pk.n) ∧ r * inv = 1 ∧ OS2IP blinded = (m * r ^ pk.e.val : ZMod pk.n).val

theorem blind_eq_ok {msg salt r blinded inv} : O.blind pk msg salt r = .ok (blinded, inv) ↔
    ∃ r' ∈ r, Blinds O pk msg salt r'.val (toZMod inv) blinded.toList := by
  simp only [Options.blind, Options.encode, bind_eq_ok, orError_eq_ok, unit?_eq_some, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, octets_eq_iff, toZMod_mul, toZMod_pow, Blinds, Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨EM, e, m, hm, r, rfl, u, hu, hb, rfl⟩
    refine ⟨r, rfl, _, ⟨EM, e, rfl⟩, toZMod_residue (n := pk.n) _ ▸ exists_unit.1 ⟨m, hm⟩, ?_, ?_⟩
    · rw [← inv_eq u, hu, toZMod_ofNat]
    · rw [hb, hm, hu, toZMod_residue, toZMod_ofNat]
  · rintro ⟨r, rfl, _, ⟨EM, e, rfl⟩, hm, hr, hb⟩
    obtain ⟨m, hm⟩ := exists_unit.2 (toZMod_residue (n := pk.n) _ ▸ hm)
    exact ⟨EM, e, m, hm, r, rfl, ⟨.ofNat _ r, inv, toZMod_injective (by rw [toZMod_mul, toZMod_ofNat, hr, toZMod_one])⟩,
      rfl, by rw [hb, hm, toZMod_residue, toZMod_ofNat], rfl⟩

/-- 4.3: `s` represents an `e`-th root of the residue that `m` represents. -/
def Root (pk : PublicKey) (m s : ℕ) : Prop := s < pk.n ∧ m = ((s : ZMod pk.n) ^ pk.e.val).val

theorem blindSign_eq_ok {S : Server} {blinded sig} : S.blindSign blinded = .ok sig ↔
    RSASP1 S.sk (OS2IP blinded) = some (OS2IP sig.toList) ∧ Root S.pk (OS2IP blinded) (OS2IP sig.toList) := by
  have pow (s : GF S.pk.n) : (s ^ S.pk.e.val).val = ((s.val : ZMod S.pk.n) ^ S.pk.e.val).val := by
    rw [← toZMod, ← toZMod_pow, toZMod, ZMod.val_cast_of_lt (val_lt _)]
  simp only [Server.blindSign, bind_eq_ok, orError_eq_ok, GF.ofNat?_eq_some, Root, pow]
  constructor
  · rintro ⟨_, e, s, rfl, h⟩
    split at h <;> cases h
    exact OS2IP_octets s ▸ ⟨e, s.val_lt, .symm ‹_›⟩
  · rintro ⟨e, lt, h⟩
    refine ⟨_, e, ⟨_, lt⟩, rfl, (if_yes h.symm ..).trans (congrArg Except.ok (octets_eq_iff.2 ?_))⟩
    exact (ZMod.val_cast_of_lt lt).symm

/-- 4.3: a server with a key pair returns the root, which is unique. -/
theorem blindSign_iff_root {S : Server} (h : KeyPair S.pk S.sk) {blinded sig} :
    S.blindSign blinded = .ok sig ↔ Root S.pk (OS2IP blinded) (OS2IP sig.toList) := by
  refine blindSign_eq_ok.trans (and_iff_right_of_imp fun ⟨lt, e⟩ => ?_)
  rw [RSASP1_eq, RSADP_eq_some h, RSAEP_eq, if_yes lt, e, ← Nat.cast_pow, ZMod.val_natCast]

/-- 4.4. -/
theorem finalize_eq_ok {msg blindSig inv sig} : O.finalize pk msg blindSig inv = .ok sig ↔
    blindSig.length = size 256 pk.n ∧ OS2IP sig.toList = (OS2IP blindSig * toZMod inv : ZMod pk.n).val ∧
      O.verify pk msg sig.toList := by
  rw [← toZMod_residue, ← toZMod_mul, ← octets_eq_iff, Options.finalize]
  split_ifs with h h' <;> simp_all [pure, Except.pure]
  · rintro rfl; exact h'
  · rintro rfl; exact h'

/-- 4.5: the message is what follows a prefix of the right length. -/
theorem message_eq_some {p : Preparation} {input msg} :
    p.message input = some msg ↔ ∃ msgPrefix, (p.prepare msg msgPrefix).toList = input := by
  simp only [Preparation.message, Option.ite_none_right_eq_some, Option.some.injEq, slice_eq, Preparation.prepare,
    Vector.toList_append, toList_first, List.take_length, List.take_of_length_le (Nat.le_succ _)]
  refine ⟨fun ⟨h, e⟩ => ⟨first _ input h, by simp [← e]⟩, ?_⟩
  rintro ⟨x, rfl⟩; simp

end Standards.Rfc9474Second.Mathematics
