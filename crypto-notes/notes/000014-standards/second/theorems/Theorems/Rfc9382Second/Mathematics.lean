import Theorems.Rfc8032
import Theorems.Sec1.Conversions
import Theorems.Sp800186.Curves
import Standards.Rfc9382Second

/-! SPAKE2 in Mathlib's groups, and the groups of Table 1 as such groups. -/
namespace Standards.Rfc9382Second
open Process

/-! ## Strings -/

theorem digit_eq (x i : ℕ) {n} (h : i < n) : digit x i = (bytesLE (.ofNat (8 * n) x))[i] := by
  ext j hj
  rw [digit, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  simp [bytesLE, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, hj, Nat.testBit_div_two_pow, add_comm]
  omega

theorem len_eq (S : Bytes) : len S = bytesLE (.ofNat (8 * 8) S.length) := by
  ext1 i hi; simp only [len, Vector.getElem_ofFn, digit_eq _ _ hi]

theorem natOfBytesLE_len {S : Bytes} (h : S.length < 256 ^ 8) : natOfBytesLE (len S) = S.length := by
  rw [len_eq, natOfBytesLE_bytesLE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ (8 * 8)) h]

/-- A framed string determines its parts. -/
theorem framed_injective {S S' : List Bytes} {X : Bytes} (h : framed S = some X) (h' : framed S' = some X) : S = S' := by
  simp only [framed, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨⟨h, e⟩, h', rfl⟩ := h, h'
  induction S generalizing S' with
  | nil => cases S' <;> simp_all [← List.length_eq_zero_iff]
  | cons s S ih =>
    obtain _ | ⟨s', S'⟩ := S'
    · simp [← List.length_eq_zero_iff] at e
    simp only [List.flatMap_cons, List.append_assoc, List.forall_mem_cons] at *
    obtain ⟨a, e⟩ := List.append_inj e (by simp)
    obtain ⟨rfl, b⟩ := List.append_inj e (by rw [← natOfBytesLE_len h.1, a, natOfBytesLE_len h'.1])
    rw [ih h.2 h'.2 b]

theorem halves_append {n : ℕ} (X : Vector Byte (n + n)) : halves X .A ++ halves X .B = X := by
  ext1 i hi
  simp only [halves, Vector.getElem_append, Vector.getElem_ofFn]
  split
  · rfl
  · congr 1; omega

variable {G R : Type}

theorem Setting.scalar_eq (S : Setting G) (w : Fin S.p) : S.scalar w = bytesBE (.ofNat _ w) := by
  ext1 i hi
  simp only [scalar, bytesBE, Vector.getElem_ofFn, Vector.getElem_reverse, Fin.val_rev]
  rw [digit_eq _ _ (n := S.p.log2 / 8 + 1) (by omega)]; congr 1; omega

/-- The scalar has as many bytes as `p` has digits to the base 256, and they hold it. -/
theorem Setting.scalar_spec (S : Setting G) (w : Fin S.p) :
    (S.scalar w).size = (Nat.digits 256 S.p).length ∧ natOfBytesBE (S.scalar w) = w := by
  have := NeZero.ne S.p
  constructor
  · rw [Nat.length_digits _ _ (by norm_num) this, Vector.size, Nat.log2_eq_log_two, show 256 = 2 ^ 8 from rfl,
      Nat.log_pow_left]
  · rw [scalar_eq, natOfBytesBE_bytesBE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact w.2.trans (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ## Two parties -/

/-- Each message of one party reaches the other, and both complete. Messages can cross. -/
inductive Exchange {μ ε α β : Type} : Process μ ε α → Process μ ε β → α → β → Prop
  | complete {a b} : Exchange (complete a) (complete b) a b
  | right {m p q a b} : Exchange p (q m) a b → Exchange (transmit m p) (receive q) a b
  | left {m p q a b} : Exchange (p m) q a b → Exchange (receive p) (transmit m q) a b
  | both {m m' p q a b} : Exchange (p m') (q m) a b → Exchange (transmit m (receive p)) (transmit m' (receive q)) a b

/-- Unfolds a process. -/
macro "steps" : tactic =>
  `(tactic| simp only [bind, pure, andThen, send, expect, orAbort, require, Option.elim_some, Option.elim_none, ↓reduceIte])

theorem orAbort_map {μ ε α β γ : Type} (x : Option α) (f : α → β) (e : ε) (k : β → Process μ ε γ) :
    (orAbort (x.map f) e).andThen k = (orAbort x e).andThen fun a => k (f a) := by cases x <;> rfl

section
variable [AddCommGroup G]

/-- What 3.2 says of the group. -/
structure Setting.Lawful (S : Setting G) : Prop where
  prime : S.p.Prime
  card : Nat.card G = S.p * S.h
  order : addOrderOf S.P = S.p
  decode_iff : ∀ m X, S.decode m = some X ↔ S.encode X = m

variable {S : Setting G} (s : Shared S) {n k : ℕ} (F : Primitives (n + n) k)

theorem Shared.K_eq (r x X) : s.K r x X = (S.h * x.val) • (X - s.w.val • s.element r.peer) := by
  rw [K, smul_smul, mul_comm]

theorem Shared.K_share (r x y) : s.K r x (s.share r.peer y) = (S.h * x.val * y.val) • S.P := by
  rw [K_eq, share, add_sub_cancel_left, smul_smul]

/-- `K` depends only on the class of the share modulo the elements that `h` cancels, and `p` cancels it. -/
theorem Shared.K_add (r x X) {T : G} (hT : S.h • T = 0) : s.K r x (X + T) = s.K r x X := by
  simp only [K, add_sub_right_comm, smul_add, hT, add_zero]

theorem Shared.p_smul_K (h : S.Lawful) (r x X) : S.p • s.K r x X = 0 := by
  rw [K, smul_comm, smul_smul S.p, ← h.card, card_nsmul_eq_zero', smul_zero]

/-- Both parties derive the same values. -/
theorem Shared.secrets_peer (x y) :
    s.secrets F .B y (s.share .A x) = (s.secrets F .A x (s.share .B y)).map fun (Ke, cA, cB) => (Ke, cB, cA) := by
  have e : s.K .B y (s.share .A x) = s.K .A x (s.share .B y) :=
    (s.K_share .B y x).trans ((by rw [mul_right_comm]; exact (s.K_share .A x y).symm))
  simp only [secrets, TT, e, ↓reduceIte, reduceCtorEq, Role.peer, Option.bind_eq_bind, Option.map_bind]
  refine Option.bind_congr fun TT _ => ?_
  simp only [Function.comp]
  obtain _ | ⟨Ke, Kc⟩ := s.keys F TT; · rfl
  simp only [Option.bind_some]
  cases F.MAC (Kc .A) TT <;> cases F.MAC (Kc .B) TT <;> rfl

theorem Shared.exchange (h : S.Lawful) {x y Ke c} (e : s.secrets F .A x (s.share .B y) = some (Ke, c)) :
    Exchange (s.party F .A x) (s.party F .B y) Ke Ke := by
  have d (X) := (h.decode_iff _ X).2 rfl
  simp only [party]; steps
  refine .right ?_; simp only [d]; steps
  refine .left ?_; simp only [d]; steps; simp only [s.secrets_peer, e, Option.map_some]; steps
  refine .right ?_; steps
  refine .left ?_; steps
  exact .complete

/-- When a party completes, and what it has sent by then. -/
theorem Shared.run_iff (h : S.Lawful) {r x m c sent Ke} :
    (s.party F r x).run [m, c] = (sent, some (.ok Ke)) ↔ ∃ X c', S.encode X = m ∧
      s.secrets F r x X = some (Ke, c', c) ∧ sent = [S.encode (s.share r x), c'] := by
  simp only [← h.decode_iff]
  cases r <;> simp only [party] <;> steps <;> simp only [run] <;> cases S.decode m <;> steps <;> simp [run]
  all_goals
    rename_i X
    obtain _ | ⟨Ke', c', c''⟩ := s.secrets F _ x X <;> steps <;> simp [run]
    by_cases e : c = c'' <;> simp [e, andThen, run] <;> grind

end

/-! ## Coordinates -/

section
variable [AddCommGroup G] [Zero R] [Add R] [Sub R] [SMul ℕ R]

/-- `f` gives the coordinates of the elements of the group `G`, and `P` is the generator. -/
structure Setting.Coordinates (S : Setting R) (f : G → R) (P : G) : Prop where
  injective : f.Injective
  zero : f 0 = 0
  add : ∀ X Y, f (X + Y) = f X + f Y
  sub : ∀ X Y, f (X - Y) = f X - f Y
  smul : ∀ (k : ℕ) X, f (k • X) = k • f X
  base : f P = S.P
  decode_iff : ∀ m Y, S.decode m = some Y ↔ ∃ X, f X = Y ∧ S.encode Y = m

/-- The setting on the group itself. -/
noncomputable abbrev Setting.pull (S : Setting R) (f : G → R) (P : G) : Setting G :=
  {S with P, encode := fun X => S.encode (f X), decode := fun m => (S.decode m).bind (Function.partialInv f)}

variable {S : Setting R} {f : G → R} {P : G}

theorem Setting.Coordinates.decode_pull (c : S.Coordinates f P) (m X) :
    (S.pull f P).decode m = some X ↔ (S.pull f P).encode X = m := by
  simp only [Option.bind_eq_some_iff, c.decode_iff, c.injective.isPartialInv _ _]
  exact ⟨by rintro ⟨_, ⟨_, -, e⟩, rfl⟩; exact e, fun e => ⟨_, ⟨X, rfl, e⟩, rfl⟩⟩

theorem Setting.Coordinates.decode (c : S.Coordinates f P) (m) : S.decode m = ((S.pull f P).decode m).map f := by
  ext Y; simp only [c.decode_iff, Option.map_eq_some_iff, c.decode_pull]; grind

abbrev Shared.push (s : Shared (S.pull f P)) : Shared S := {s with element := fun r => f (s.element r)}

variable (c : S.Coordinates f P) (s : Shared (S.pull f P)) {n k : ℕ} (F : Primitives (n + n) k)
include c

theorem Shared.share_push (r x) : s.push.share r x = f (s.share r x) := by simp [share, c.add, c.smul, c.base]

theorem Shared.K_push (r x X) : s.push.K r x (f X) = f (s.K r x X) := by simp [K, c.sub, c.smul]

theorem Shared.secrets_push (r x X) : s.push.secrets F r x (f X) = s.secrets F r x X := by
  simp only [secrets, TT, share_push c, K_push c, ← apply_ite f]; rfl

/-- A party that computes with coordinates behaves as one that computes in the group. -/
theorem Shared.party_push (r x) : s.push.party F r x = s.party F r x := by
  conv_lhs => unfold party; rw [funext c.decode]
  cases r <;> simp only [party, bind, orAbort_map, share_push c, secrets_push c]

end

theorem sec1_coordinates {K : Fq} [K.Valid] (D : Domain K) [D.Valid] :
    (sec1 D).Coordinates (fun X : D.Point => (X.1 : Affine D.toCurve)) D.base where
  injective := Subtype.val_injective
  zero := Curve.Point.val_zero
  add := Curve.Point.val_add
  sub := Curve.Point.val_sub
  smul := Curve.Point.val_nsmul
  base := rfl
  decode_iff _ _ := Option.filter_eq_some_iff.trans
    ⟨fun ⟨a, b⟩ => ⟨⟨_, Sec1.octetsToPoint_onCurve _ a⟩, rfl, of_decide_eq_true b⟩,
     by rintro ⟨X, rfl, rfl⟩; exact ⟨Sec1.octetsToPoint_pointToOctets _ _ X.2, decide_eq_true rfl⟩⟩

theorem ofLength_eq_some {n} {decode : Vector Byte n → Option G} {m Y} :
    ofLength n decode m = some Y ↔ ∃ X, decode X = some Y ∧ X.toList = m := by
  unfold ofLength
  refine ⟨fun e => ?_, ?_⟩
  · split at e <;> [exact ⟨_, e, by simp_all⟩; cases e]
  · rintro ⟨X, e, rfl⟩
    rw [dif_yes (by simp), ← e]; congr 1; ext1; simp

theorem twisted_coordinates {p} [NeZero p] [GF.OddPrime p] {E : Edwards (GF p)} [E.Complete] {l h n} [NeZero l]
    (P : E.Point) {encode : _ → Vector Byte n} {decode}
    (e : ∀ {s Y}, decode s = some Y ↔ E.OnCurve Y ∧ encode Y = s) :
    Setting.Coordinates (R := Twisted E) ⟨l, h, P.1, (encode ·), ofLength n decode⟩ (fun X : E.Point => X.1) P where
  injective := Subtype.val_injective
  zero := rfl
  add := Edwards.Point.val_add
  sub := Edwards.Point.val_sub
  smul k X := ((Edwards.Represents.ofAffine X).mul k).toAffine.symm
  base := rfl
  decode_iff m Y := ofLength_eq_some.trans
    ⟨by rintro ⟨_, a, rfl⟩; exact ⟨⟨_, (e.1 a).1⟩, rfl, congrArg Vector.toList (e.1 a).2⟩,
     by rintro ⟨X, rfl, rfl⟩; exact ⟨_, e.2 ⟨X.2, rfl⟩, rfl⟩⟩

/-! ## The groups of Table 1 -/

namespace Group
set_option exponentiation.threshold 448

@[reducible] def Point : Group → Type
  | .P256 => Sp800186.P256.Point
  | .P384 => Sp800186.P384.Point
  | .P521 => Sp800186.P521.Point
  | .edwards25519 => Rfc7748.edwards25519.Point
  | .edwards448 => Rfc7748.edwards448.Point

variable (g : Group)

noncomputable instance : AddCommGroup g.Point :=
  match g with | .P256 | .P384 | .P521 | .edwards25519 | .edwards448 => inferInstance

def val : {g : Group} → g.Point → g.Element
  | .P256, X | .P384, X | .P521, X | .edwards25519, X | .edwards448, X => X.1

def base : (g : Group) → g.Point
  | .P256 | .P384 | .P521 => Domain.base _
  | .edwards25519 => Rfc7748.edwards25519.base
  | .edwards448 => Rfc7748.edwards448.base

theorem coordinates : g.setting.Coordinates val g.base :=
  match g with
  | .P256 | .P384 | .P521 => sec1_coordinates _
  | .edwards25519 => twisted_coordinates Rfc7748.edwards25519.base Rfc8032.Ed25519.decode_eq_some
  | .edwards448 => twisted_coordinates Rfc7748.edwards448.base Rfc8032.Ed448.decode_eq_some

theorem lawful : (g.setting.pull val g.base).Lawful :=
  have e := g.coordinates.decode_pull
  match g, e with
  | .P256, e | .P384, e | .P521, e => ⟨Domain.Valid.prime, Domain.Valid.card.trans (mul_comm ..), Domain.Valid.order, e⟩
  | .edwards25519, e => ⟨Rfc7748.primes25519.2.1, Rfc7748.order_edwards25519.2.trans (mul_comm ..),
      Rfc7748.order_edwards25519.1, e⟩
  | .edwards448, e => ⟨Rfc7748.primes448.2.1, Rfc7748.order_edwards448.2.trans (mul_comm ..),
      Rfc7748.order_edwards448.1, e⟩

theorem not_dvd_cofactor : ¬g.setting.p ∣ g.setting.h := by cases g <;> decide +kernel

theorem decompress_mem {X Y} (e : g.decompress X = some Y) : ∃ Z, val Z = Y :=
  match g, X, Y, e with
  | .P256, _, _, e | .P384, _, _, e | .P521, _, _, e => ⟨⟨_, Sec1.octetsToPoint_onCurve _ e⟩, rfl⟩
  | .edwards25519, _, _, e => ⟨⟨_, (Rfc8032.Ed25519.decode_eq_some.1 e).1⟩, rfl⟩
  | .edwards448, _, _, e => ⟨⟨_, (Rfc8032.Ed448.decode_eq_some.1 e).1⟩, rfl⟩

theorem suitable_iff (X) : g.suitable X ↔ ∃ Y, g.decompress X = some (val Y) ∧ addOrderOf Y = g.setting.p := by
  have := Fact.mk g.lawful.prime
  have c := g.coordinates
  have order (Y : g.Point) : val Y ≠ 0 ∧ g.setting.p • val Y = 0 ↔ addOrderOf Y = g.setting.p := by
    rw [← c.smul, ← c.zero, c.injective.ne_iff, c.injective.eq_iff, addOrderOf_eq_prime_iff, and_comm]
  simp only [suitable, Option.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, e, h⟩ => by obtain ⟨Y, rfl⟩ := g.decompress_mem e; exact ⟨Y, e, (order Y).1 h⟩,
    fun ⟨Y, e, h⟩ => ⟨_, e, (order Y).2 h⟩⟩

/-- `M` and `N` have order `p`. -/
theorem order_element (r) : ∃ Y, val Y = g.element r ∧ addOrderOf Y = g.setting.p := by
  have := Fact.mk g.lawful.prime
  have c := g.coordinates
  obtain ⟨Y, e⟩ := g.decompress_mem (Option.some_get _).symm
  refine ⟨Y, e, addOrderOf_eq_prime ?_ (c.injective.ne_iff.1 ?_)⟩
  · by_cases h : g.setting.h = 1
    · have := g.lawful.card
      rw [h, mul_one] at this
      exact this ▸ card_nsmul_eq_zero'
    · rw [← c.injective.eq_iff, c.smul, c.zero, e]
      cases g <;> first | exact absurd rfl h | cases r <;> decide +kernel
  · rw [c.zero, e]; cases g <;> cases r <;> decide +kernel

end Group

/-! ## Point generation -/

theorem firstValue_eq_some {α : Type} {f : ℕ → Option α} {i a} :
    firstValue f i = some a ↔ ∃ n, IsLeast {n | i ≤ n ∧ f n ≠ none} n ∧ f n = some a := by
  constructor
  · refine firstValue.partial_correctness f (fun i a => ∃ n, IsLeast {n | i ≤ n ∧ f n ≠ none} n ∧ f n = some a) ?_ i a
    intro next ih i a e
    split at e
    · exact ⟨i, ⟨⟨le_rfl, by simp [*]⟩, fun _ h => h.1⟩, by simp_all⟩
    · obtain ⟨n, ⟨h, h'⟩, e⟩ := ih _ _ e
      exact ⟨n, ⟨⟨by have := h.1; omega, h.2⟩, fun m c => h' ⟨by grind, c.2⟩⟩, e⟩
  · rintro ⟨n, ⟨h, h'⟩, e⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1
    induction d generalizing i with
    | zero => rw [firstValue]; simp_all
    | succ d ih =>
      have : f i = none := by_contra fun c => by have := h' ⟨le_rfl, c⟩; omega
      rw [firstValue, this]
      have a : i + 1 + d = i + (d + 1) := by omega
      exact ih (a ▸ e) ⟨by omega, a ▸ h.2⟩ (a ▸ fun m c => h' ⟨by have := c.1; omega, c.2⟩)

theorem firstValue_filter {α : Type} {f : ℕ → α} {p : α → Bool} {a} :
    firstValue (fun i => (some (f i)).filter p) = some a ↔ ∃ n, IsLeast {n | p (f n)} n ∧ f n = a := by
  simp only [firstValue_eq_some, zero_le, true_and, ne_eq, Option.filter_eq_none_iff, Option.filter_eq_some_iff]
  simp only [Option.some.injEq, forall_eq', not_not]
  exact exists_congr fun n => and_congr_right fun h => ⟨(·.1), fun e => ⟨e, e ▸ h.1⟩⟩

theorem hashBlock_eq (seed h i) :
    hashBlock seed h i = (fun X => Fips180.SHA256.bytes X (by simp))^[i] (Fips180.SHA256.bytes seed h) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem Group.getElem_candidate (g : Group) (seed h i j) (hj : j < g.size) :
    (g.candidate seed h i)[j] = g.format j (hashBlock seed h (i + j / 32))[j % 32] := by
  simp [candidate]

theorem Group.generate_iff (g : Group) (seed h X) : g.generate seed h = some X ↔
    ∃ i, IsLeast {i | g.suitable (g.candidate seed h i)} i ∧ g.candidate seed h i = X := firstValue_filter

end Standards.Rfc9382Second
