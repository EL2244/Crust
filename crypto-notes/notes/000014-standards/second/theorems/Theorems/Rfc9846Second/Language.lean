import Mathlib.Order.Bounds.Defs
import Standards.Rfc9846Second
import Theorems.Basic

/-! # RFC 9846, second text: numbers as digits, and the reader as the inverse of the writer -/
namespace Standards.Rfc9846Second
variable {n x floor ceiling : ℕ} {X Y rest : Bytes}

/-! ## 3.1, 3.3 Numbers -/

theorem value_eq (X : Bytes) : value X = natOfBytesBE X := by
  rw [natOfBytesBE_eq, value, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp

theorem value_append (X Y : Bytes) : value (X ++ Y) = value X * 256 ^ Y.length + value Y := by
  simp only [value_eq, ← natOfBitsMsb_bitsOfBytesMsb, natOfBitsMsb, bitsOfBytesMsb_append, List.reverse_append,
    natOfBitsLsb_append, List.length_reverse, length_bitsOfBytesMsb, pow_mul]
  ring

@[simp] theorem value_nil : value [] = 0 := rfl
@[simp] theorem value_singleton (b : Byte) : value [b] = b.toNat := by simp [value]

theorem value_lt (X : Bytes) : value X < 256 ^ X.length := by
  induction X using List.reverseRecOn with
  | nil => simp
  | append_singleton X b ih => have := b.isLt; simp [value_append, pow_succ]; omega

theorem digits_eq (n x : ℕ) : digits n x = bytesBE (.ofNat (8 * n) x) := by
  ext i hi j hj
  have : 8 * (n - 1 - i) + j < 8 * n := by omega
  simp only [digits, bytesBE, bytesLE, Vector.getElem_ofFn, Vector.getElem_reverse, ← BitVec.getLsbD_eq_getElem,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_div_two_pow]
  simp [hj, this, add_comm j]

theorem value_digits (n x : ℕ) : value (digits n x) = x % 256 ^ n := by
  rw [digits_eq, value_eq, natOfBytesBE_bytesBE, BitVec.toNat_ofNat, pow_mul]; rfl

theorem value_injective (h : X.length = Y.length) (e : value X = value Y) : X = Y := by
  induction X using List.reverseRecOn generalizing Y with
  | nil => exact (List.length_eq_zero_iff.1 h.symm).symm
  | append_singleton X a ih =>
    obtain rfl | ⟨Y, b, rfl⟩ := Y.eq_nil_or_concat'
    · simp at h
    · have := a.isLt; have := b.isLt
      simp [value_append] at h e
      rw [ih h (by omega), BitVec.eq_of_toNat_eq (show a.toNat = b.toNat by omega)]

/-- The digits are the one string of `n` bytes with this value. -/
theorem eq_digits_iff (h : x < 256 ^ n) : X = (digits n x).toList ↔ X.length = n ∧ value X = x :=
  ⟨by rintro rfl; simp [value_digits, Nat.mod_eq_of_lt h],
    fun e => value_injective (by simp [e.1]) (by rw [value_digits, Nat.mod_eq_of_lt h, e.2])⟩

theorem digits_value (X : Vector Byte n) : digits n (value X) = X :=
  Vector.toList_inj.1 ((eq_digits_iff (by simpa using value_lt X)).2 ⟨by simp, rfl⟩).symm

theorem digits_append (n m x y : ℕ) (h : y < 256 ^ m) :
    (digits (n + m) (x * 256 ^ m + y)).toList = (digits n x).toList ++ (digits m y).toList := by
  refine value_injective (by simp) ?_
  rw [value_append, value_digits, value_digits, value_digits, Vector.length_toList, Nat.mod_eq_of_lt h, pow_add,
    mul_comm (256 ^ n), Nat.mod_mul, Nat.mul_add_mod_of_lt h, add_comm (x * _), Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add, mul_comm, add_comm]

theorem value_eq_zero : value X = 0 ↔ ∀ b ∈ X, b = 0 := by
  induction X using List.reverseRecOn with
  | nil => simp
  | append_singleton X b ih => simp [value_append, ih, or_imp, forall_and, BitVec.toNat_eq (x := b)]

/-! ## 3.4 Vectors -/

theorem lt_pow_iff_width (h : 0 < n) : x < 256 ^ n ↔ width x ≤ n := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa [width]
  · rw [show 256 ^ n = 2 ^ (8 * n) from (pow_mul 2 8 n).symm, ← Nat.log2_lt hx, width]; omega

theorem width_isLeast (x : ℕ) : IsLeast {n | 0 < n ∧ x < 256 ^ n} (width x) :=
  ⟨⟨Nat.succ_pos _, (lt_pow_iff_width (Nat.succ_pos _)).2 le_rfl⟩, fun _ h => (lt_pow_iff_width h.1).1 h.2⟩

theorem cut_eq_some {x : Vector Byte n} : cut n X = some (x, rest) ↔ X = x.toList ++ rest := by
  unfold cut
  constructor
  · intro h; split at h <;> cases h; simp
  · rintro rfl; simp [← Vector.toList_inj]

theorem unprefixed_eq_some : unprefixed floor ceiling X = some (Y, rest) ↔
    ∃ Z, prefixed floor ceiling Y = some Z ∧ X = Z ++ rest := by
  simp only [unprefixed, prefixed, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, cut_eq_some, guard,
    Option.pure_def, Option.ite_none_right_eq_some, Option.failure_eq_none, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨l, _, rfl, _, ⟨h, -⟩, c, _, rfl, rfl, rfl⟩
    exact ⟨_, ⟨by simpa, rfl⟩, by simp [digits_value]⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    have e : value (digits (width ceiling) Y.length) = Y.length := by
      rw [value_digits, Nat.mod_eq_of_lt (h.2.trans_lt (width_isLeast _).1.2)]
    exact ⟨_, Y ++ rest, by simp, (), ⟨by rwa [e], trivial⟩, (first _ Y).cast e.symm, rest, by simp [Vector.toList_cast],
      by simp [Vector.toList_cast], rfl⟩

theorem elements_eq_some {α : Type} {read : Bytes → Option (α × Bytes)} {write : α → Option Bytes}
    (inverse : ∀ X a rest, read X = some (a, rest) ↔ ∃ Y, write a = some Y ∧ X = Y ++ rest)
    (nonempty : ∀ a, write a ≠ some []) {l} :
    elements read X = some l ↔ ∃ L, l.mapM write = some L ∧ X = L.flatten := by
  induction l generalizing X with
  | nil => rw [elements]; by_cases h : X = [] <;> simp [h, Option.bind_eq_some_iff]
  | cons a l ih =>
    have (Y) (h : write a = some Y) : Y ≠ [] := fun e => nonempty a (e ▸ h)
    rw [elements]
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq]
    split
    · simp only [Option.some.injEq, List.nil_eq, reduceCtorEq, false_iff]
      rintro ⟨_, ⟨Y, h, L, _, rfl⟩, e⟩
      simp_all
    · simp only [Option.bind_eq_some_iff, Prod.exists, inverse, Option.ite_none_right_eq_some, Option.map_eq_map,
        Option.map_eq_some_iff, List.cons.injEq]
      constructor
      · rintro ⟨_, _, ⟨Y, h, rfl⟩, -, _, e, rfl, rfl⟩
        obtain ⟨L, hL, rfl⟩ := ih.1 e
        exact ⟨_, ⟨Y, h, L, hL, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨Y, h, L, hL, rfl⟩, rfl⟩
        exact ⟨a, _, ⟨Y, h, rfl⟩, by simpa [List.length_pos_iff] using this Y h, l, ih.2 ⟨L, hL, rfl⟩, rfl, rfl⟩

/-- The number of bytes that every value takes at least. -/
def Ty.least : Ty → ℕ
  | uint n | constant n _ | block n | array n _ => n
  | string floor ceiling | vector floor ceiling _ => width ceiling + floor
  | empty => 0
  | followed T U => T.least + U.least

theorem Ty.least_le : ∀ {T : Ty} {v X}, T.write v = some X → T.least ≤ X.length := by
  have pre {floor ceiling X Y} (h : prefixed floor ceiling X = some Y) : width ceiling + floor ≤ Y.length := by
    obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; simp [g.1]
  intro T
  induction T <;> intro v X h
  case uint | constant => obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; simp [least]
  case block => cases h; simp [least]
  case string => exact pre h
  case array => simp [write, Option.filter_eq_some_iff] at h; simp [least, h.2]
  case vector => obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; exact pre h
  case empty => simp [least]
  case followed a b =>
    simp only [write, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h
    simpa [least] using Nat.add_le_add (a ha) (b hb)

/-- Constants fit, and the elements of vectors take space. -/
def Ty.proper : Ty → Bool
  | constant n v => v < 256 ^ n
  | array _ T | vector _ _ T => T.proper ∧ 0 < T.least
  | followed T U => T.proper ∧ U.proper
  | _ => true

/-- The reader accepts the representation of a value at the start of the stream, and nothing else. -/
theorem Ty.read_eq_some : ∀ {T : Ty}, T.proper → ∀ X v rest,
    T.read X = some (v, rest) ↔ ∃ Y, T.write v = some Y ∧ X = Y ++ rest := by
  have number {n x X rest} : (∃ y : Vector Byte n, X = y.toList ++ rest ∧ value y = x) ↔
      x < 256 ^ n ∧ X = (digits n x).toList ++ rest :=
    ⟨by rintro ⟨y, rfl, rfl⟩; exact ⟨by simpa using value_lt y, by rw [digits_value]⟩,
      fun h => ⟨_, h.2, by rw [value_digits, Nat.mod_eq_of_lt h.1]⟩⟩
  have many {T : Ty} (h : 0 < T.least) (a) (e : T.write a = some []) : False := by simpa [h.ne'] using least_le e
  intro T
  induction T <;> intro proper X v rest
  case uint => simpa [read, write, cut_eq_some, and_assoc] using number
  case constant => simpa [read, write, cut_eq_some, and_assoc, Option.filter_eq_some_iff] using number
  case block => simp [read, write, cut_eq_some]
  case string => exact unprefixed_eq_some
  case empty => simp [read, write]
  case array T ih =>
    simp only [Ty.proper, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true, decide_eq_true_eq] at proper
    simp only [read, write, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, cut_eq_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, elements_eq_some (ih proper.1) (many proper.2), Option.filter_eq_some_iff,
      Option.map_eq_map, Option.map_eq_some_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨y, _, rfl, _, ⟨L, hL, e⟩, rfl, rfl⟩
      exact ⟨_, ⟨⟨L, hL, e.symm⟩, by simp⟩, rfl⟩
    · rintro ⟨_, ⟨⟨L, hL, rfl⟩, rfl⟩, rfl⟩
      exact ⟨first _ L.flatten, rest, by simp, v, ⟨L, hL, by simp⟩, rfl, rfl⟩
  case vector T ih =>
    simp only [Ty.proper, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true, decide_eq_true_eq] at proper
    simp only [read, write, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, unprefixed_eq_some,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq, elements_eq_some (ih proper.1) (many proper.2)]
    constructor
    · rintro ⟨_, _, ⟨Z, hZ, rfl⟩, _, ⟨L, hL, rfl⟩, rfl, rfl⟩
      exact ⟨Z, ⟨L, hL, hZ⟩, rfl⟩
    · rintro ⟨Z, ⟨L, hL, hZ⟩, rfl⟩
      exact ⟨_, rest, ⟨Z, hZ, rfl⟩, v, ⟨L, hL, rfl⟩, rfl, rfl⟩
  case followed T U a b =>
    simp only [Ty.proper, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true] at proper
    obtain ⟨v, w⟩ := v
    simp only [read, write, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, a proper.1, b proper.2,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ⟨Y, hY, rfl⟩, _, _, ⟨Z, hZ, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨_, ⟨Y, hY, Z, hZ, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨Y, hY, Z, hZ, rfl⟩, rfl⟩
      exact ⟨v, _, ⟨Y, hY, by simp⟩, w, rest, ⟨Z, hZ, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

theorem Ty.parse_eq_some {T : Ty} (h : T.proper) {v} : T.parse X = some v ↔ T.write v = some X := by
  simp [parse, Option.filter_eq_some_iff, read_eq_some h]

/-- No representation begins another, and no two values have the same. -/
theorem Ty.write_prefix {T : Ty} (h : T.proper) {v w} (hv : T.write v = some X) (hw : T.write w = some (X ++ Y)) :
    v = w ∧ Y = [] := by
  have := ((read_eq_some h _ v Y).2 ⟨X, hv, rfl⟩).symm.trans ((read_eq_some h _ w []).2 ⟨_, hw, by simp⟩)
  simpa using this

theorem proper_types : (∀ T ∈ [Data, longer, Handshake, AlertMessage, HkdfLabel, Record], T.proper) ∧
    (∀ t, (VariantRecord t).all (·.proper)) ∧ (∀ n t, (body n t).all (·.proper)) ∧
    ∀ e t, (extensionData e t).all (·.proper) := by
  refine ⟨by decide, fun t => ?_, fun n t => ?_, fun e t => ?_⟩
  · unfold VariantRecord; split <;> decide
  · unfold body; split <;> rfl
  · unfold extensionData; split <;> decide

/-- The floors of these vectors are the size of one least element: an identity, a binder, and the extension
supported_versions in either hello message. -/
theorem floors : PskIdentity.least = 7 ∧ PskBinderEntry.least = 33 ∧
    Extension.least + SupportedVersionsClient.least = 7 ∧ Extension.least + SupportedVersionsServer.least = 6 := by
  decide

end Standards.Rfc9846Second
