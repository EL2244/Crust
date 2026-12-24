import Standards.X690Second
import Theorems.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-! X.690: each relation on octets that the distinguished rules leave is the graph of the function that runs. -/
namespace Standards.X690Second.Mathematics

/-! ## Numbers -/

theorem bits_88 (o : Byte) : bits 8 8 o = o.toNat / 128 := by have := o.isLt; simp [bits]; omega
theorem bits_71 (o : Byte) : bits 7 1 o = o.toNat % 128 := by simp [bits]; omega
theorem bits_81 (o : Byte) : bits 8 1 o = o.toNat := by have := o.isLt; simp [bits]; omega
theorem bits_87 (o : Byte) : bits 8 7 o = o.toNat / 64 := by have := o.isLt; simp [bits]; omega
theorem bits_66 (o : Byte) : bits 6 6 o = o.toNat / 32 % 2 := by simp [bits]; omega
theorem bits_51 (o : Byte) : bits 5 1 o = o.toNat % 32 := by simp [bits]; omega

theorem bits_lt (w : ℕ) (o : Byte) : bits w 1 o < 2 ^ w := by
  have := Nat.mod_lt (2 * o.toNat) (Nat.two_pow_pos (w + 1))
  simp only [bits, pow_succ] at *; omega

/-- 6.1: the number is that of Mathlib's digits. -/
theorem number_eq (w : ℕ) (x : Bytes) : number w x = Nat.ofDigits (2 ^ w) (x.reverse.map (bits w 1)) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x o ih => simp [number, Nat.ofDigits_cons, add_comm] at *; simp [ih, add_comm]

theorem number_concat (w : ℕ) (x : Bytes) (o) : number w (x ++ [o]) = 2 ^ w * number w x + bits w 1 o := by
  simp [number]

theorem number_cons (w : ℕ) (x : Bytes) (o) :
    number w (o :: x) = bits w 1 o * (2 ^ w) ^ x.length + number w x := by
  simp [number_eq, Nat.ofDigits_append, add_comm, mul_comm]

theorem number_lt (w : ℕ) (x : Bytes) : number w x < (2 ^ w) ^ x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [number]
  | append_singleton x o ih =>
    have := bits_lt w o
    rw [number_concat, List.length_append, List.length_singleton, pow_succ']; nlinarith

theorem digits_eq {w : ℕ} : ∀ {x y : Bytes}, x.length = y.length → number w x = number w y →
    x.map (bits w 1) = y.map (bits w 1)
  | [], [], _, _ => rfl
  | a :: x, b :: y, l, h => by
    have l : x.length = y.length := by simpa using l
    have hx := number_lt w x
    have hy := number_lt w y
    rw [number_cons, number_cons, l] at h; rw [l] at hx
    have := congrArg (· / (2 ^ w) ^ y.length) h
    have pos : 0 < (2 ^ w) ^ y.length := by positivity
    simp only [mul_comm _ ((2 ^ w) ^ y.length), Nat.mul_add_div pos, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
      add_zero] at this
    simp [this, digits_eq (w := w) l (by rw [this] at h; omega)]

theorem eq_of_number {x y : Bytes} (l : x.length = y.length) (h : number 8 x = number 8 y) : x = y :=
  (List.map_injective_iff.2 fun a b e => BitVec.eq_of_toNat_eq (by simpa [bits_81] using e)) (digits_eq l h)

/-- 10.1: `places` is the least positive number of digits that suffices. -/
theorem places_le_iff {w n k : ℕ} (hw : 0 < w) (hk : 0 < k) : places w n ≤ k ↔ n < (2 ^ w) ^ k := by
  rw [places, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hw, ← pow_mul, mul_comm]
  rcases eq_or_ne n 0 with rfl | h
  · simp [hk, hw]
  · exact Nat.log2_lt h

theorem places_pos (w n : ℕ) : 0 < places w n := Nat.succ_pos _

theorem places_eq {w n k : ℕ} (hw : 0 < w) (h : n < (2 ^ w) ^ (k + 1)) (h' : k ≠ 0 → (2 ^ w) ^ k ≤ n) :
    places w n = k + 1 := by
  have := (places_le_iff hw k.succ_pos).2 h
  have := places_pos w n
  rcases eq_or_ne k 0 with rfl | hk
  · omega
  · have := (places_le_iff (n := n) hw (Nat.pos_of_ne_zero hk)).not.2 (by simpa using h' hk); omega

theorem lt_places {w : ℕ} (hw : 0 < w) (n : ℕ) : n < (2 ^ w) ^ places w n := (places_le_iff hw (places_pos ..)).1 le_rfl

theorem places_number {w : ℕ} (hw : 0 < w) {o s} (h : s ≠ [] → bits w 1 o ≠ 0) :
    places w (number w (o :: s)) = s.length + 1 :=
  places_eq hw (number_lt w (o :: s)) fun hs => by
    have := Nat.pos_of_ne_zero (h (by rintro rfl; simp at hs))
    rw [number_cons]; nlinarith [Nat.zero_le (number w s), Nat.pow_pos (n := s.length) (Nat.two_pow_pos w)]

@[simp] theorem length_base256 (k n : ℕ) : (base256 k n).length = k := by simp [base256]

theorem base256_succ (k n : ℕ) : base256 (k + 1) n = .ofNat 8 (n / 256 ^ k) :: base256 k n := by
  simp [base256, List.range_succ]

theorem number_base256 (k n : ℕ) : number 8 (base256 k n) = n % 256 ^ k := by
  induction k with
  | zero => simp [base256, number, Nat.mod_one]
  | succ k ih => rw [base256_succ, number_cons, ih, bits_81, Nat.mod_pow_succ]; simp; ring

theorem base256_number (x : Bytes) : base256 x.length (number 8 x) = x :=
  eq_of_number (by simp) ((number_base256 ..).trans (Nat.mod_eq_of_lt (number_lt 8 x)))

/-- The last `k` digits in base 128. -/
def chain (k n : ℕ) : Bytes := (List.range k).reverse.map fun i => .ofNat 8 (128 * min i 1 + n / 128 ^ i % 128)

theorem chain_succ (k n : ℕ) : chain (k + 1) n = .ofNat 8 (128 * min k 1 + n / 128 ^ k % 128) :: chain k n := by
  simp [chain, List.range_succ]

theorem number_chain (k n : ℕ) : number 7 (chain k n) = n % 128 ^ k := by
  induction k with
  | zero => simp [chain, number, Nat.mod_one]
  | succ k ih =>
    rw [chain_succ, number_cons, ih, bits_71, Nat.mod_pow_succ, show (chain k n).length = k by simp [chain]]
    have : (128 * min k 1 + n / 128 ^ k % 128) % 256 % 128 = n / 128 ^ k % 128 := by omega
    simp [this]; ring

theorem chained_cons {o s} : Chained (o :: s) ↔ if s = [] then bits 8 8 o = 0 else bits 8 8 o = 1 ∧ Chained s := by
  constructor
  · rintro ⟨_ | ⟨a, most⟩, last, e, h, h'⟩ <;> simp at e
    · simp [e, h']
    · obtain ⟨rfl, rfl⟩ := e
      simpa using ⟨h o (by simp), most, last, rfl, fun x hx => h x (by simp [hx]), h'⟩
  · split
    · rintro h; subst s; exact ⟨[], o, rfl, by simp, h⟩
    · rintro ⟨h, most, last, rfl, h₁, h₂⟩; exact ⟨o :: most, last, rfl, by simpa [h] using h₁, h₂⟩

theorem not_chained_nil : ¬Chained [] := by simp [Chained]

theorem chained_chain (k n : ℕ) : Chained (chain (k + 1) n) := by
  induction k with
  | zero => simp [chain, chained_cons, bits_88]; omega
  | succ k ih => rw [chain_succ, chained_cons, if_no (by simp [chain])]; exact ⟨by simp [bits_88]; omega, ih⟩

theorem eq_of_chained : ∀ {x y : Bytes}, Chained x → Chained y → x.map (bits 7 1) = y.map (bits 7 1) → x = y
  | [], _, h, _, _ | _, [], _, h, _ => (not_chained_nil h).elim
  | a :: x, b :: y, hx, hy, h => by
    obtain ⟨e, h⟩ : _ ∧ _ := by simpa using h
    have l := congrArg List.length h
    rw [chained_cons] at hx hy
    have ext (h : bits 8 8 a = bits 8 8 b) : a = b :=
      BitVec.eq_of_toNat_eq (by simp only [bits_88, bits_71] at *; omega)
    cases x <;> cases y <;> simp at l hx hy
    · rw [ext (hx.trans hy.symm)]
    · rw [ext (hx.1.trans hy.1.symm), eq_of_chained hx.2 hy.2 h]

/-- 8.19.2. -/
theorem subidentifier_iff {n s} : Subidentifier n s ↔ s = base128 n := by
  have lead {o s} (c : Chained (o :: s)) (h : s ≠ []) : bits 7 1 o ≠ 0 ↔ o ≠ 0x80 := by
    rw [chained_cons, if_no h] at c
    have := c.1; simp only [bits_88, bits_71, ne_eq, ← BitVec.toNat_inj] at *; simp; omega
  have len {n s} (h : Subidentifier n s) : s.length = places 7 n := by
    obtain ⟨c, rfl, h⟩ := h
    cases s with
    | nil => exact (not_chained_nil c).elim
    | cons o s => exact (places_number (by decide) fun hs => (lead c hs).2 (by simpa using h)).symm
  have base : Subidentifier n (base128 n) := by
    have c := chained_chain (n.log2 / 7) n
    refine ⟨c, (number_chain ..).trans (Nat.mod_eq_of_lt (lt_places (w := 7) (by decide) n)), ?_⟩
    have := fun h => (places_le_iff (w := 7) (n := n) (k := n.log2 / 7) (by decide) h).not
    have lt := lt_places (w := 7) (by decide) n
    change (chain (n.log2 / 7 + 1) n).head? ≠ _
    simp only [places] at *
    generalize n.log2 / 7 = k at *
    simp only [chain_succ, List.head?_cons, ne_eq, Option.some.injEq, ← BitVec.toNat_inj]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have h₁ : 0 < n / 128 ^ k := Nat.div_pos (by simpa using this hk) (by positivity)
      have h₂ : n / 128 ^ k < 128 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using lt)
      simp; omega
  exact ⟨fun h => eq_of_chained h.1 base.1 (digits_eq ((len h).trans (len base).symm) (h.2.1.trans base.2.1.symm)),
    fun h => h ▸ base⟩

/-! ## Identifier and length octets -/

theorem code_lt (c : Class) : c.code < 4 := by cases c <;> decide
theorem form_lt (f : Form) : f.code < 2 := by cases f <;> decide

/-- 8.1.2: the sender has no option. -/
theorem identifier_iff {t f x} : Identifier t f x ↔ x = identifier t f := by
  have := code_lt t.class
  have := form_lt f
  have same {s} (big : ¬t.number ≤ 30) : Chained s ∧ number 7 s = t.number ∧ (∀ o ∈ s.head?, bits 7 1 o ≠ 0) ↔
      s = base128 t.number := by
    rw [← subidentifier_iff, Subidentifier]
    refine and_congr_right fun c => and_congr_right fun e => ?_
    match s, c with
    | [], c => exact (not_chained_nil c).elim
    | o :: s, c =>
      have : 30 < bits 7 1 o ∨ bits 8 8 o = 1 := by
        rw [chained_cons] at c; split at c
        · subst s; simp [number] at e; omega
        · exact .inr c.1
      simp only [bits_71, bits_88] at this
      have := o.isLt
      simp [bits_71]; simp [← BitVec.toNat_inj]; omega
  unfold Identifier identifier
  constructor
  · rintro ⟨o, s, rfl, h₁, h₂, h⟩
    have := o.isLt
    split at h <;> rename_i hn
    · simp [hn, h.2, ← BitVec.toNat_inj, bits_87, bits_66, bits_51] at *; omega
    · have := h.1
      simp only [bits_87, bits_66, bits_51] at h₁ h₂ this
      simp [hn, (same hn).1 h.2, ← BitVec.toNat_inj]; omega
  · rintro rfl
    refine ⟨_, _, rfl, by simp [bits_87]; omega, by simp [bits_66]; omega, ?_⟩
    split <;> rename_i hn
    · simp [bits_51]; omega
    · exact ⟨by simp [bits_51]; omega, (same hn).2 rfl⟩

theorem shortForm_iff {n x} : ShortForm n x ↔ n ≤ 127 ∧ x = [.ofNat 8 n] := by
  constructor
  · rintro ⟨o, rfl, h, rfl⟩; simp [bits_88, bits_71, ← BitVec.toNat_inj] at *; omega
  · rintro ⟨h, rfl⟩; exact ⟨_, rfl, by simp [bits_88]; omega, by simp [bits_71]; omega⟩

/-- 8.1.3.5: the long forms have from `places 8 n` to 126 subsequent octets. -/
theorem longForm_iff {n x} :
    LongForm n x ↔ ∃ k, places 8 n ≤ k ∧ k ≤ 126 ∧ x = .ofNat 8 (128 + k) :: base256 k n := by
  constructor
  · rintro ⟨o, s, rfl, hs, h₁, h₂, h₃, rfl⟩
    have := o.isLt
    refine ⟨s.length, (places_le_iff (by decide) (List.length_pos_iff.2 hs)).2 (number_lt ..), ?_, ?_⟩ <;>
      simp [bits_88, bits_71, ← BitVec.toNat_inj, base256_number] at * <;> omega
  · rintro ⟨k, h₁, h₂, rfl⟩
    have := places_pos 8 n
    refine ⟨_, _, rfl, by rw [← List.length_pos_iff]; simp; omega, by simp [bits_88]; omega, by simp [bits_71]; omega,
      by simp [← BitVec.toNat_inj]; omega, ?_⟩
    exact (number_base256 ..).trans (Nat.mod_eq_of_lt ((places_le_iff (w := 8) (by decide) (by omega)).1 h₁))

/-- 10.1. -/
theorem length_iff {n x} : Definite n x ∧ Fewest n x ↔ length n = some x := by
  have := places_pos 8 n
  simp only [Fewest, Definite, shortForm_iff, longForm_iff, length]
  constructor
  · rintro ⟨⟨h, rfl⟩ | ⟨k, h₁, h₂, rfl⟩, few⟩
    · simp [h]
    · have : ¬n ≤ 127 := fun h => by have := few _ (.inl ⟨h, rfl⟩); simp at this; omega
      have := few _ (.inr ⟨places 8 n, le_rfl, by omega, rfl⟩)
      obtain rfl : k = places 8 n := by simp at this; omega
      simp [*]
  · split_ifs with h h' <;> rintro ⟨⟩
    · exact ⟨.inl ⟨h, rfl⟩, by rintro _ (⟨-, rfl⟩ | ⟨k, -, -, rfl⟩) <;> simp⟩
    · exact ⟨.inr ⟨_, le_rfl, h', rfl⟩, by rintro _ (⟨h, -⟩ | ⟨k, _, -, rfl⟩) <;> simp_all⟩

/-- 8.1.3.5: the definite form exists below `256^126`. -/
theorem length_isSome (n : ℕ) : (length n).isSome ↔ n < 256 ^ 126 := by
  have := places_le_iff (w := 8) (n := n) (k := 126) (by decide) (by decide)
  unfold length; split_ifs with h h' <;> simp_all
  exact h.trans_lt (by decide)

theorem octets_iff {e : Encoding} {x} : e.Octets .distinguished x ↔ e.octets = some x := by
  simp [Encoding.Octets, Encoding.octets, identifier_iff, ← and_assoc, length_iff, eq_comm (a := x)]

/-! ## Reading -/

theorem takeWhile_chained {s : Bytes} (c : Chained s) (y : Bytes) :
    ((s ++ y).takeWhile (bits 8 8 · = 1)).length + 1 = s.length := by
  obtain ⟨most, last, rfl, h, h'⟩ := c
  rw [List.append_assoc, List.takeWhile_append_of_pos (by simpa using h)]; simp [h']

theorem parts_octets {e : Encoding} {x} (h : e.octets = some x) (rest : Bytes) :
    parts (x ++ rest) = some (e, rest) := by
  obtain ⟨⟨c, n⟩, f, contents⟩ := e
  obtain ⟨l, hl, rfl⟩ : ∃ l, _ ∧ _ := by simpa [Encoding.octets] using h
  obtain ⟨o, s, e, h₁, h₂, h₃⟩ := identifier_iff.2 (rfl : identifier ⟨c, n⟩ f = _)
  have hk : (if bits 5 1 o = 31 then ((s ++ (l ++ (contents ++ rest))).takeWhile (bits 8 8 · = 1)).length + 1 else 0) =
      s.length := by
    split at h₃
    · rw [if_no (by omega), h₃.2]; rfl
    · rw [if_yes h₃.1, takeWhile_chained h₃.2.1]
  have hn : (if s.length = 0 then bits 5 1 o else number 7 s) = n := by
    split at h₃
    · simp [h₃]
    · rw [if_no (by rintro h; rw [List.length_eq_zero_iff.1 h] at h₃; exact not_chained_nil h₃.2.1)]; exact h₃.2.2.1
  have hf : (if bits 6 6 o = 0 then Form.primitive else .constructed) = f := by cases f <;> simp [h₂, Form.code]
  have hc (h) : [Class.universal, .application, .contextSpecific, .private][bits 8 7 o]'h = c := by
    cases c <;> simp [h₁, Class.code]
  obtain ⟨i, rfl, a, b⟩ | ⟨i, y, rfl, ne, a, b, -, d⟩ := (length_iff.2 hl).1
  all_goals simp only [e, parts, List.append_assoc, List.cons_append, List.nil_append] at hk ⊢
  · simp only [hk, List.drop_left, List.take_left, hn, hf, hc]; simp [a, b]
  · simp only [hk, List.drop_left, List.take_left, hn, hf, hc]; simp [a, b, d, ne, List.drop_append]

/-- 8.1.1: a complete encoding is read back from any string that begins with it. -/
theorem next_iff {x e rest} : next x = some (e, rest) ↔ ∃ y, e.octets = some y ∧ x = y ++ rest := by
  simp only [next, Option.filter_eq_some_iff, decide_eq_true_eq, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, y, h, e⟩ => ⟨y, h, e.symm⟩, fun ⟨y, h, e⟩ => ⟨e ▸ parts_octets h rest, y, h, e.symm⟩⟩

/-- 12.1: the encodings are self-delimiting. -/
theorem octets_prefix {e e' : Encoding} {x x' y y'} (h : e.octets = some x) (h' : e'.octets = some x')
    (p : x ++ y = x' ++ y') : e = e' ∧ x = x' := by
  have := (parts_octets h y).symm.trans (p ▸ parts_octets h' y')
  simp_all

theorem pairs_iff {α β : Type} {R : α → β → Prop} {a b} : Pairs R a b ↔ List.Forall₂ R a b := by
  induction a generalizing b <;> cases b <;> simp_all [Pairs]

theorem forall₂_iff_mapM {α β : Type} {f : α → Option β} {a b} :
    List.Forall₂ (f · = some ·) a b ↔ a.mapM f = some b := by
  induction a generalizing b <;> cases b <;> simp_all [Option.bind_eq_some_iff]

theorem pairs_octets {es : List Encoding} {xs} :
    Pairs (·.Octets .distinguished) es xs ↔ es.mapM Encoding.octets = some xs := by
  rw [← forall₂_iff_mapM, pairs_iff]; exact iff_of_eq (by congr; ext; exact octets_iff)

theorem series_iff {es x} : Series .distinguished es x ↔ series es = some x := by
  simp [Series, series, pairs_octets, eq_comm (a := x)]

theorem series_cons {e es x} : series (e :: es) = some x ↔
    ∃ y z, e.octets = some y ∧ series es = some z ∧ x = y ++ z := by
  simp [series, Option.bind_eq_some_iff]; grind

theorem next_nil : next [] = none := rfl

theorem split_iff {x es} : split x = some es ↔ series es = some x := by
  induction es generalizing x with
  | nil => unfold split; split <;> simp_all [series, eq_comm (a := [])]; rintro rfl; simp_all [next_nil]
  | cons e es ih =>
    rw [series_cons]; unfold split; split <;> rename_i h
    · simp; intro y hy z _ e; rw [next_iff.2 ⟨y, hy, e⟩] at h; cases h
    · obtain ⟨y, hy, rfl⟩ := next_iff.1 h
      simp only [Option.map_eq_some_iff, List.cons.injEq]
      constructor
      · rintro ⟨_, h, rfl, rfl⟩; exact ⟨_, _, hy, ih.1 h, rfl⟩
      · rintro ⟨y', z, hy', hz, p⟩
        obtain ⟨rfl, rfl⟩ := octets_prefix hy hy' p
        exact ⟨_, List.append_cancel_left p ▸ ih.2 hz, rfl, rfl⟩

end Standards.X690Second.Mathematics
