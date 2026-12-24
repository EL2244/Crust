import Standards.Rfc9420Second
import Standards.Rfc9846.Lemmas
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.Forall2

/-! The presentation language of RFC 9420 is a prefix code, and the closed forms satisfy the recurrences of the text. -/
namespace Standards.Rfc9420Second.Mathematics
open Format Rfc8032 Rfc9846
variable {α β : Type} {X e rest : Bytes} {n : Nat}

/-- 2.1: results without a fault. -/
theorem bind_ok {x : Result α} {f : α → Result β} {b} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {a b : α} : (pure a : Result α) = .ok b ↔ a = b := by simp [pure, Except.pure]

theorem orElse_ok {x : Option α} {a fault} : orElse fault x = .ok a ↔ x = some a := by cases x <;> simp [orElse]

theorem require_ok {p : Prop} [Decidable p] {fault u} : require fault p = .ok u ↔ p := by
  unfold require; split <;> simp [*]

/-- 2.1: a number is written with the digits that denote it. -/
theorem digits_iff {x} {v : Vector Byte n} : digits n x = .ok v ↔ natOfBytesBE v = x := by
  unfold digits
  constructor
  · intro h; split at h <;> cases h; exact natOfBytesBE_bytesBE _
  · rintro rfl
    have := Rfc8439.natOfBytesLE_lt v.toList.reverse
    rw [dif_yes (by simpa [natOfBytesBE] using this), BitVec.ofNatLT_eq_ofNat, bytesBE_ofNat]

theorem split_iff {x : Vector Byte n} : split n X = some (x, rest) ↔ X = x.toList ++ rest := fixed_eq_some

private theorem exists_vector {x} :
    (∃ v : Vector Byte n, natOfBytesBE v = x ∧ v.toList = e) ↔ e.length = n ∧ natOfBytesBE e = x :=
  ⟨by rintro ⟨v, h, rfl⟩; exact ⟨by simp, h⟩, by rintro ⟨rfl, h⟩; exact ⟨first _ e, by simpa using h, by simp⟩⟩

/-- 2.1.2: the header has the least prefix that admits the length. -/
theorem header_iff : header n = .ok e ↔ ∃ k ≤ 2, IsLeast {k | n < 2 ^ usable k} k ∧
    e.length = 2 ^ k ∧ natOfBytesBE e = k * 2 ^ usable k + n := by
  have least (p : Nat → Prop) [DecidablePred p] (k : Nat) :
      [0, 1, 2].find? (p ·) = some k ↔ k ≤ 2 ∧ IsLeast {k | p k} k := by
    show _ ↔ k ≤ 2 ∧ p k ∧ ∀ j, p j → k ≤ j
    have (j : Nat) : j < 2 ↔ j = 0 ∨ j = 1 := by omega
    match k with
    | 0 | 1 | 2 | k + 3 => by_cases p 0 <;> by_cases p 1 <;> by_cases p 2 <;> simp [*] <;> grind
  simp only [header, bind_ok, orElse_ok, pure_ok, digits_iff, least, and_assoc, exists_vector]

/-- Table 1. -/
theorem header_cases : header n = .ok e ↔ n < 64 ∧ e.length = 1 ∧ natOfBytesBE e = n ∨
    64 ≤ n ∧ n < 16384 ∧ e.length = 2 ∧ natOfBytesBE e = 0x4000 + n ∨
    16384 ≤ n ∧ n < 2 ^ 30 ∧ e.length = 4 ∧ natOfBytesBE e = 0x80000000 + n := by
  simp only [header, bind_ok, orElse_ok, pure_ok, digits_iff, exists_vector]
  by_cases n < 64 <;> by_cases n < 16384 <;> by_cases n < 1073741824 <;> simp [usable, *] <;> omega

/-- 2.1.2: a header is read if and only if it is that of the length. -/
theorem readHeader_iff : readHeader X = some (n, rest) ↔ ∃ e, header n = .ok e ∧ X = e ++ rest := by
  simp only [readHeader, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, split_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, v, _, rfl, h, rfl, rfl⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨e, h, rfl⟩
    have key : ∃ b, (e ++ rest).head? = some b ∧ e.length = 2 ^ (b.toNat / 2 ^ 6) ∧
        natOfBytesBE e % 2 ^ usable (b.toNat / 2 ^ 6) = n := by
      rcases header_cases.1 h with ⟨_, l, v⟩ | ⟨_, _, l, v⟩ | ⟨_, _, l, v⟩
      · match e, l with
        | [a], _ =>
          simp [natOfBytesBE, natOfBytesLE] at v
          simp [natOfBytesBE, natOfBytesLE, show a.toNat / 64 = 0 by omega, usable]; omega
      · match e, l with
        | [a, b], _ =>
          have := b.isLt
          simp [natOfBytesBE, natOfBytesLE] at v
          simp [natOfBytesBE, natOfBytesLE, show a.toNat / 64 = 1 by omega, usable]; omega
      · match e, l with
        | [a, b, c, d], _ =>
          have := b.isLt; have := c.isLt; have := d.isLt
          simp [natOfBytesBE, natOfBytesLE] at v
          simp [natOfBytesBE, natOfBytesLE, show a.toNat / 64 = 2 by omega, usable]; omega
    obtain ⟨b, hb, l, v⟩ := key
    have : (first (2 ^ (b.toNat / 2 ^ 6)) e (Nat.le_of_eq l.symm)).toList = e := by simp [← l]
    exact ⟨b, hb, first _ e _, rest, by rw [this], by rw [this, v, h], by rw [this, v], rfl⟩

theorem unframed_iff {x : Bytes} : unframed X = some (x, rest) ↔ ∃ e, framed x = .ok e ∧ X = e ++ rest := by
  simp only [unframed, framed, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, split_iff, readHeader_iff,
    bind_ok, pure, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨e, h, rfl⟩, v, _, rfl, rfl, rfl⟩; exact ⟨_, ⟨e, by simpa using h, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨e, h, ⟨rfl⟩⟩, rfl⟩; exact ⟨_, x ++ rest, ⟨e, h, by simp⟩, first _ x, rest, by simp, by simp, rfl⟩

private theorem mapM_cons_ok {f : α → Result β} {a l r} :
    (a :: l).mapM f = .ok r ↔ ∃ b s, f a = .ok b ∧ l.mapM f = .ok s ∧ b :: s = r := by
  simp only [List.mapM_cons, bind_ok, pure_ok]; grind

private theorem elements_iff {read : Bytes → Option (α × Bytes)} {encode : α → Result Bytes}
    (h : ∀ {X a rest}, read X = some (a, rest) ↔ ∃ e, encode a = .ok e ∧ X = e ++ rest) {l : List α} :
    elements read X = some l ↔ ∃ parts, l.mapM encode = .ok parts ∧ [] ∉ parts ∧ X = parts.flatten := by
  induction l generalizing X with
  | nil =>
    rw [Rfc9420Second.elements]
    by_cases X = [] <;> simp [*, pure, Except.pure, Option.bind_eq_some_iff]
  | cons a l ih =>
    rw [Rfc9420Second.elements]
    simp only [mapM_cons_ok]
    split
    · refine ⟨nofun, ?_⟩
      rintro ⟨_, ⟨b, s, -, -, rfl⟩, hb, e⟩
      simp_all
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.ite_none_right_eq_some, pure,
        Option.some.injEq, List.cons.injEq, h]
      constructor
      · rintro ⟨_, _, ⟨e, he, rfl⟩, lt, _, hl, rfl, rfl⟩
        obtain ⟨s, hs, hn, rfl⟩ := ih.1 hl
        exact ⟨_, ⟨e, s, he, hs, rfl⟩, by simp at lt ⊢; grind, rfl⟩
      · rintro ⟨_, ⟨e, s, he, hs, rfl⟩, hn, rfl⟩
        simp only [List.mem_cons, not_or] at hn
        exact ⟨a, _, ⟨e, he, rfl⟩, by simpa [List.length_pos_iff] using Ne.symm hn.1, l, ih.2 ⟨s, hs, hn.2, rfl⟩,
          rfl, rfl⟩

/-- 2.1: a format reads the encodings of values, and nothing else. -/
theorem read_iff (T : Format α) {a : α} : T.read X = some (a, rest) ↔ ∃ e, T.encode a = .ok e ∧ X = e ++ rest := by
  induction T generalizing X rest with
  | uint n =>
    simp only [Format.read, encode, Option.map_eq_some_iff, Prod.exists, split_iff, bind_ok, pure_ok, digits_iff]
    grind
  | array n => simp [Format.read, encode, split_iff]
  | octets => exact unframed_iff
  | vector T ih =>
    simp only [Format.read, encode, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, unframed_iff,
      elements_iff ih, bind_ok, require_ok, pure, Option.some.injEq, Prod.mk.injEq]
    grind
  | seq T U ihT ihU =>
    obtain ⟨a, b⟩ := a
    simp only [Format.read, encode, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ihT, ihU, bind_ok,
      pure_ok, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    grind
  | view T lower raise inverse ih =>
    simp only [Format.read, encode, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ih, bind_ok,
      orElse_ok, pure, Option.some.injEq, Prod.mk.injEq, inverse]
    grind

theorem decode_iff (T : Format α) {a : α} : T.decode X = .ok a ↔ T.encode a = .ok X := by
  have : T.decode X = .ok a ↔ T.read X = some (a, []) := by unfold Format.decode; split <;> simp_all
  simp [this, read_iff]

/-- 2.1: no encoding begins another. -/
theorem prefix_free (T : Format α) {a b : α} {e' : Bytes} (ha : T.encode a = .ok e) (hb : T.encode b = .ok e')
    (h : e <+: e') : a = b ∧ e = e' := by
  obtain ⟨rest, rfl⟩ := h
  have := ((read_iff T).2 ⟨e, ha, rfl⟩).symm.trans ((read_iff T).2 ⟨_, hb, (List.append_nil _).symm⟩)
  simp_all

theorem encode_inj (T : Format α) {a b : α} (ha : T.encode a = .ok e) (hb : T.encode b = .ok e) : a = b :=
  (prefix_free T ha hb List.prefix_rfl).1

/-- 13.5. -/
theorem GREASE_eq : GREASE = [0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A, 0x8A8A, 0x9A9A, 0xAAAA,
    0xBABA, 0xCACA, 0xDADA, 0xEAEA] := rfl

variable (S : Suite) (s : S.Secret)

/-- 7.4: the sequence of path secrets. -/
def pathSecret : Nat → Result S.Secret
  | 0 => pure s
  | n + 1 => do DeriveSecret S (← pathSecret n) (ascii "path")

theorem pathSecret_succ (n : Nat) :
    pathSecret S s (n + 1) = DeriveSecret S s (ascii "path") >>= (pathSecret S · n) := by
  induction n with
  | zero => simp [pathSecret]
  | succ n ih => rw [pathSecret, ih, bind_assoc]; rfl

theorem pathSecrets_iff {n : Nat} {l last} : pathSecrets S s n = .ok (l, last) ↔
    (List.range n).mapM (pathSecret S s) = .ok l ∧ pathSecret S s n = .ok last := by
  induction n generalizing s l with
  | zero => simp [pathSecrets, pathSecret, pure, Except.pure]
  | succ n ih =>
    simp only [pathSecrets, List.range_succ_eq_map, mapM_cons_ok, List.mapM_map, Function.comp_def, pathSecret_succ,
      bind_ok, pure_ok, Prod.exists, Prod.mk.injEq, show pathSecret S s 0 = pure s from rfl]
    constructor
    · rintro ⟨t, e, _, _, h, rfl, rfl⟩
      exact ⟨⟨_, _, rfl, e ▸ ((ih t).1 h).1, rfl⟩, t, e, ((ih t).1 h).2⟩
    · rintro ⟨⟨_, _, rfl, h, rfl⟩, t, e, h'⟩
      exact ⟨t, e, _, _, (ih t).2 ⟨by rw [e] at h; exact h, h'⟩, rfl, rfl⟩

/-- 8.4: `psk_secret_[i]` for the first `i` of the PSKs. -/
def pskStep (psks : List (PreSharedKeyID × Bytes)) : (i : Nat) → i ≤ psks.length → Result S.Secret
  | 0, _ => .ok (zero S)
  | i + 1, _ => do
    let secret ← pskStep psks i (by omega)
    let extracted ← S.Extract (zero S) psks[i].2
    S.Extract (← ExpandWithLabel S extracted (ascii "derived psk") (← PSKLabel.encode (psks[i].1, i, psks.length)) S.Nh)
      secret

theorem pskSecret_eq (psks) : pskSecret S psks = pskStep S psks psks.length (Nat.le_refl _) := by
  suffices ∀ i h, pskStep S psks i h = (psks.zipIdx.take i).foldlM _ (zero S) by
    rw [this, List.take_of_length_le (by simp)]; rfl
  intro i h
  induction i with
  | zero => rfl
  | succ i ih => simp [pskStep, ih, List.take_add_one, show i < psks.length from h]

/-- Figure 25. -/
theorem treeSecret_root (d : Nat) : treeSecret S s d ⟨d, 0⟩ = .ok s := by simp [treeSecret, pure, Except.pure]

theorem treeSecret_children {d k : Nat} (h : k < d) (i : Nat) :
    treeSecret S s d ⟨k, 2 * i⟩ =
      treeSecret S s d ⟨k + 1, i⟩ >>= (ExpandWithLabel S · (ascii "tree") (ascii "left") S.Nh) ∧
    treeSecret S s d ⟨k, 2 * i + 1⟩ =
      treeSecret S s d ⟨k + 1, i⟩ >>= (ExpandWithLabel S · (ascii "tree") (ascii "right") S.Nh) := by
  simp [treeSecret, show d - k = d - (k + 1) + 1 by omega, List.range_succ_eq_map, List.foldrM_map, Nat.testBit_succ,
    show (2 * i + 1) / 2 = i by omega]

/-- Figure 26. -/
theorem ratchetSecret_zero (type : Nat) : ratchetSecret S s type 0 =
    ExpandWithLabel S s (ascii (if type = 1 then "application" else "handshake")) [] S.Nh := by
  simp [ratchetSecret, DeriveSecret]

/-- 9.1. -/
theorem ratchetSecret_succ (type j : Nat) : ratchetSecret S s type (j + 1) =
    ratchetSecret S s type j >>= (DeriveTreeSecret S · (ascii "secret") j S.Nh) := by
  simp [ratchetSecret, List.range_succ]

/-- 6.3.1: the reuse guard is added to the first four octets of the nonce, and adding it twice undoes it. -/
theorem guarded_guarded (key : S.Key) (g : Vector Byte 4) : guarded S (guarded S key g) g = key := by
  refine Prod.ext rfl (Vector.ext fun i _ => ?_)
  by_cases h : i < 4 <;> simp [guarded, h, BitVec.xor_assoc]

/-- 6.2: decoding undoes encoding. -/
theorem unprotectPublic_protectPublic {context a m} (h : protectPublic S s context a = .ok m) :
    unprotectPublic S s context m = .ok a := by
  simp only [protectPublic, bind_ok, require_ok, pure_ok] at h
  obtain ⟨_, ⟨wire, -⟩, tag, h, rfl⟩ := h
  obtain ⟨_, _, _⟩ := a
  cases wire
  simp only [unprotectPublic, bind_ok, require_ok, pure_ok]
  exact ⟨tag, h, (), rfl, trivial⟩

/-- 6.3: decoding undoes encoding, whatever the padding, if the AEAD algorithm opens what it seals and the sender is a
member. -/
theorem unprotectPrivate_protectPrivate (aead : ∀ key aad x c, S.Seal key aad x = .ok c → S.Open key aad c = .ok x)
    {s' : S.Secret} {t : Tree} {a j padding r m} (member : ∀ L, a.content.sender = .member L → (t.leaf L).isSome)
    (h : protectPrivate S s s' t.depth a j padding r = .ok m) : unprotectPrivate S s s' t m = .ok a := by
  obtain ⟨_, ⟨_, _, sender, _, content⟩, auth⟩ := a
  cases sender <;> try cases h
  simp only [protectPrivate, bind_ok, require_ok, pure_ok, orElse_ok] at h
  obtain ⟨_, ⟨rfl, -⟩, g, rfl, key, hk, aad, ha, x, hx, c, hc, key', hk', aad', ha', y, hy, c', hc', rfl⟩ := h
  simp only [unprotectPrivate, bind_ok, require_ok, pure_ok, orElse_ok, decode_iff]
  exact ⟨_, hk', _, ha', _, aead _ _ _ _ hc', _, hy, (), member _ rfl, _, hk, _, ha, _, aead _ _ _ _ hc,
    ((content, auth), _), (read_iff _).2 ⟨x, hx, rfl⟩, (), fun _ => List.eq_of_mem_replicate, rfl⟩

end Standards.Rfc9420Second.Mathematics
