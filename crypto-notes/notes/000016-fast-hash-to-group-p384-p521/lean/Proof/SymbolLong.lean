import Proof.SymbolLimbs

/-!
# The long numbers of the symbol routine
-/
namespace Symbol
open NistP.Inversion

set_option exponentiation.threshold 600

/-- The words of an integer matrix. -/
def words (T : Mat) : Matrix := ⟨word T.u, word T.v, word T.q, word T.r⟩

/-- What the proofs use of a field's constants, for the modulus `p`. -/
structure Field.Good (F : Field) (p : Nat) : Prop where
  p_holds : Holds (F.p.map PUT) F.limbs p
  inv : (2 : Int) ^ 60 ∣ (F.inv.toNat : Int) * p + 1
  room : 128 * (p : Int) < 2 ^ (60 * (F.limbs - 1) + 60)
  two : 2 ≤ F.limbs

theorem good384 : P384.Good (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) :=
  ⟨⟨rfl, by simp only [P384, List.map, Limbs]; decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide⟩

theorem good521 : P521.Good (2 ^ 521 - 1) :=
  ⟨⟨rfl, by simp only [P521, List.map, Limbs]; decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide⟩

/-! ## The update -/

theorem update_none {a b : List Word} {n : Nat} {A B A' B' : Int} {T : Mat} (hn : 2 ≤ n)
    (ha : Holds a n A) (hb : Holds b n B) (hT : T.RowsLe (2 ^ 60))
    (hA : 2 ^ 60 * A' = T.u * A + T.v * B) (hB : 2 ^ 60 * B' = T.q * A + T.r * B)
    (sA : |A'| < 2 ^ (60 * (n - 1) + 63)) (sB : |B'| < 2 ^ (60 * (n - 1) + 63)) :
    Holds (update a b (words T) none).1 n A' ∧ Holds (update a b (words T) none).2 n B' := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have z : umul 0 (([] : List Word).headD 0) = 0 := rfl
  have h1 := row_start (j := 0) hT.1 (by decide) [] ha hb (by simpa using hA) sA
  have h2 := row_start (j := 0) hT.2 (by decide) [] ha hb (by simpa using hB) sB
  rw [z, show ∀ x : Wide, x + 0 = x from BitVec.add_zero] at h1 h2
  simp only [update, updateLoop_eq, words]
  exact ⟨h1, h2⟩

theorem Holds.head {l : List Word} {n : Nat} {A : Int} (h : Holds l (n + 1) A) :
    ∃ c, A = (GET (l.headD 0)).toInt + 2 ^ 60 * c := by
  obtain ⟨h1, h2, rfl⟩ := h
  match l, h1, h2 with
  | x :: l, _, h2 => exact ⟨_, (val_cons h2).1⟩

theorem and_low60_lt (x : Word) : (x &&& LOW60).toNat < 2 ^ 60 := by
  rw [BitVec.toNat_and]
  exact Nat.and_lt_two_pow _ (by decide)

theorem row_some {F : Field} {p : Nat} (hF : F.Good p) {a b : List Word} {A B u v : Int}
    (ha : Holds a F.limbs A) (hb : Holds b F.limbs B) (h : |u| + |v| ≤ 2 ^ 60)
    (sA : |A| ≤ 64 * p) (sB : |B| ≤ 64 * p) :
    let x := smul (word u) (GET (a.headD 0)) + smul (word v) (GET (b.headD 0))
    let j := low x * F.inv &&& LOW60
    Holds (row (word u) (word v) j (x + umul j (F.p.headD 0)) a.tail b.tail F.p.tail) F.limbs
      (montDiv p F.inv.toNat 60 (u * A + v * B)) := by
  intro x j
  obtain ⟨hp, hw, room, two⟩ := hF
  obtain ⟨n, hn⟩ : ∃ m, F.limbs = m + 1 := ⟨F.limbs - 1, by omega⟩
  rw [hn] at ha hb hp room ⊢
  have := abs_nonneg u; have := abs_nonneg v
  have := le_abs_self u; have := le_abs_self v; have := neg_abs_le u; have := neg_abs_le v
  have eu : (word u).toInt = u := word_toInt (by omega) (by omega)
  have ev : (word v).toInt = v := word_toInt (by omega) (by omega)
  obtain ⟨ca, ea⟩ := ha.head
  obtain ⟨cb, eb⟩ := hb.head
  have ej : (j.toNat : Int) = (u * A + v * B) * F.inv.toNat % 2 ^ 60 := by
    have : j = word ((u * (GET (a.headD 0)).toInt + v * (GET (b.headD 0)).toInt) * F.inv.toNat % 2 ^ 60) := by
      rw [← and_low60, ← word_mul, word_of_toNat]
      simp only [j, x, smul_eq, wide_add, low_wide, eu, ev]
    rw [this, low60_toNat]
    apply emod_eq_of_dvd_sub
    exact ⟨-(u * ca + v * cb) * F.inv.toNat, by rw [ea, eb]; ring⟩
  have size := montDiv_size (M := p) (w := F.inv.toNat) (N := 60) (j := 0) (Int.natCast_nonneg p)
    (by rw [Nat.add_zero]; exact hw) h sA sB
  have hj : j.toNat < 2 ^ 60 := and_low60_lt _
  refine row_start h hj F.p ha hb ?_ ?_
  · rw [plain_eq hp (Int.natCast_nonneg p), ej, montDiv_exact hw]
  · have : (2 : Int) ^ (60 * n + 63) = 8 * 2 ^ (60 * (n + 1 - 1) + 60) := by
      rw [show 60 * n + 63 = 3 + (60 * (n + 1 - 1) + 60) by omega, pow_add]; norm_num
    simp only [pow_zero, one_mul, add_zero] at size
    omega

theorem update_some {F : Field} {p : Nat} (hF : F.Good p) {a b : List Word} {A B : Int} {T : Mat}
    (ha : Holds a F.limbs A) (hb : Holds b F.limbs B) (hT : T.RowsLe (2 ^ 60))
    (sA : |A| ≤ 64 * p) (sB : |B| ≤ 64 * p) :
    Holds (update a b (words T) (some F)).1 F.limbs (montDiv p F.inv.toNat 60 (T.u * A + T.v * B)) ∧
    Holds (update a b (words T) (some F)).2 F.limbs (montDiv p F.inv.toNat 60 (T.q * A + T.r * B)) := by
  simp only [update, updateLoop_eq, words]
  exact ⟨row_some hF ha hb hT.1 sA sB, row_some hF ha hb hT.2 sA sB⟩

/-! ## The ends of a long number -/

theorem low_word {l : List Word} {n : Nat} {A : Int} (hn : 2 ≤ n) (h : Holds l n A) :
    GET (l.getD 0 0) + (GET (l.getD 1 0) <<< 60) = word A := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨x, l, a, rfl, -, hl, rfl⟩ := h.uncons
  obtain ⟨c, rfl⟩ := hl.head
  have : (x :: l).getD 1 0 = l.headD 0 := by cases l <;> rfl
  rw [this, List.getD_cons_zero]
  generalize GET (l.headD 0) = y
  conv_lhs => rw [← word_of_toNat (GET x), ← word_of_toInt y, word_shl, word_add]
  apply word_congr; omega

theorem shorten_range {n : Nat} : ∀ {l : List Word} {A : Int}, Holds l (n + 2) A →
    -2 ^ (60 * n + 60) ≤ A → A < 2 ^ (60 * n + 60) → Holds (shorten l) (n + 1) A := by
  induction n with
  | zero =>
    intro l A h h1 h2
    have w := low_word le_rfl h
    obtain ⟨x, l, a, rfl, -, hl, -⟩ := h.uncons
    obtain ⟨y, rfl, -⟩ := hl.one
    simp only [List.getD_cons_zero, List.getD_cons_succ] at w
    rw [shorten, w]
    exact Holds.single (by omega) (by omega)
  | succ n ih =>
    intro l A h h1 h2
    obtain ⟨x, l, a, rfl, hx, hl, rfl⟩ := h.uncons
    have pw : (2 : Int) ^ (60 * (n + 1) + 60) = 2 ^ 60 * 2 ^ (60 * n + 60) := by
      rw [← pow_add]; congr 1; ring
    rw [pw] at h1 h2
    have := (ih hl (by omega) (by omega)).cons hx
    obtain ⟨y, l, -, rfl, -, hl, -⟩ := hl.uncons
    match l, hl.length with
    | z :: l, _ => exact this

theorem shorten_holds {l : List Word} {n : Nat} {A : Int} (hn : 2 ≤ n) (h : Holds l n A)
    (s : |A| < 2 ^ (60 * (n - 1))) : Holds (shorten l) (n - 1) A := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [abs_lt] at s
  exact shorten_range h s.1.le s.2

theorem last_msb {l : List Word} {n : Nat} {A : Int} (hn : 1 ≤ n) (h : Holds l n A) :
    (GET (l.getLastD 0)).msb = isNeg A := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction n generalizing l A with
  | zero =>
    obtain ⟨x, rfl, rfl⟩ := h.one
    simp [isNeg, BitVec.msb_eq_toInt]
  | succ n ih =>
    obtain ⟨x, l, a, rfl, hx, hl, rfl⟩ := h.uncons
    have := ih hl
    match l, hl.length with
    | z :: l, _ =>
      rw [show (x :: z :: l).getLastD 0 = (z :: l).getLastD 0 by simp, this, isNeg, isNeg]
      simp only [decide_eq_decide]; omega

/-! ## Bits of words and limbs -/

theorem testBit_add_mul {w a b : Nat} (h : a < 2 ^ w) (m : Nat) :
    (a + 2 ^ w * b).testBit m = if m < w then a.testBit m else b.testBit (m - w) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ h]

theorem value_testBit (x : List Word) : ∀ m, (value x).testBit m = (x.getD (m / 64) 0).getLsbD (m % 64) := by
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    intro m
    rw [value, testBit_add_mul a.isLt]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · rw [ih, show m / 64 = (m - 64) / 64 + 1 by omega, show m % 64 = (m - 64) % 64 by omega]; rfl

/-- All limbs, the last too, are below `2^60`. -/
def Small (l : List Word) : Prop := ∀ x ∈ l, (GET x).toNat < 2 ^ 60

/-- The number that such limbs stand for. -/
def digits : List Word → Nat
  | [] => 0
  | x :: l => (GET x).toNat + 2 ^ 60 * digits l

theorem Small.testBit {l : List Word} (h : Small l) : ∀ m, (digits l).testBit m =
    (decide (m / 60 < l.length) && (GET (l.getD (m / 60) 0)).getLsbD (m % 60)) := by
  induction l with
  | nil => simp [digits]
  | cons a l ih =>
    intro m
    rw [digits, testBit_add_mul (h a (by simp))]
    split_ifs with c
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; simp [BitVec.getLsbD]
    · rw [ih fun x hx => h x (by simp [hx]), show m / 60 = (m - 60) / 60 + 1 by omega,
        show m % 60 = (m - 60) % 60 by omega]
      simp

theorem Small.lt {l : List Word} (h : Small l) : digits l < 2 ^ (60 * l.length) := by
  induction l with
  | nil => simp [digits]
  | cons a l ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h a (by simp)
    rw [digits, List.length_cons, show 60 * (l.length + 1) = 60 + 60 * l.length by ring, pow_add]
    omega

theorem Small.holds {n : Nat} : ∀ {l : List Word}, Small l → l.length = n + 1 →
    Holds l (n + 1) (digits l) := by
  induction n with
  | zero =>
    intro l h hl
    match l, h, hl with
    | [x], h, _ => exact ⟨rfl, trivial, by simp [val, digits, toInt_of_lt (h x (by simp))]⟩
  | succ n ih =>
    intro l h hl
    match l, h, hl with
    | x :: l, h, hl =>
      have := (ih (l := l) (fun y hy => h y (by simp [hy])) (by simpa using hl)).cons (h x (by simp))
      simpa [digits] using this

theorem Holds.small {n : Nat} : ∀ {l : List Word} {A : Int}, Holds l (n + 1) A → 0 ≤ A →
    A < 2 ^ (60 * n + 60) → Small l ∧ (digits l : Int) = A := by
  induction n with
  | zero =>
    intro l A h h0 h1
    obtain ⟨x, rfl, rfl⟩ := h.one
    have := (GET x).isLt
    simp only [Small, List.mem_singleton, forall_eq, digits]
    rw [BitVec.toInt_eq_toNat_cond] at h0 h1 ⊢; split_ifs at h0 h1 ⊢ <;> omega
  | succ n ih =>
    intro l A h h0 h1
    obtain ⟨x, l, a, rfl, hx, hl, rfl⟩ := h.uncons
    have pw : (2 : Int) ^ (60 * (n + 1) + 60) = 2 ^ 60 * 2 ^ (60 * n + 60) := by
      rw [← pow_add]; congr 1; ring
    rw [pw] at h1
    obtain ⟨s, e⟩ := ih hl (by omega) (by omega)
    refine ⟨fun y hy => ?_, by rw [digits, ← e]; push_cast; rfl⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, s y hy]

theorem low60_bit (b : Nat) : LOW60.getLsbD b = decide (b < 60) := by
  rw [BitVec.getLsbD, show LOW60.toNat = 2 ^ 60 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem getD_range {α : Type} (f : Nat → α) {n i : Nat} (h : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem start_holds {F : Field} (hF : F = P384 ∨ F = P521) {x : List Word} (hl : x.length = F.words)
    (hx : value x < 2 ^ F.bits) : Holds (start x F).g F.limbs (value x) := by
  obtain ⟨n, hn, hb⟩ : ∃ n, F.limbs = n + 1 ∧ F.bits ≤ 60 * F.limbs := by
    rcases hF with rfl | rfl
    exacts [⟨6, rfl, by decide⟩, ⟨8, rfl, by decide⟩]
  have hs : Small (start x F).g := by
    intro y hy
    simp only [start, List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    rw [GET_PUT]; exact and_low60_lt _
  have len : (start x F).g.length = F.limbs := by simp [start]
  have : digits (start x F).g = value x := by
    apply Nat.eq_of_testBit_eq
    intro m
    rw [hs.testBit, len]
    by_cases c : m / 60 < F.limbs
    · simp only [start, getD_range _ c, GET_PUT, c, decide_true, Bool.true_and, value_testBit]
      have hi : (if 60 * (m / 60) / 64 + 1 < F.words then
          x.getD (60 * (m / 60) / 64 + 1) 0 <<< 1 <<< (63 - 60 * (m / 60) % 64) else 0) =
          x.getD (60 * (m / 60) / 64 + 1) 0 <<< 1 <<< (63 - 60 * (m / 60) % 64) := by
        split_ifs with d
        · rfl
        · rw [List.getD_eq_default _ _ (by omega)]; simp
      rw [hi]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, low60_bit]
      by_cases d : 60 * (m / 60) % 64 + m % 60 < 64
      · rw [show m / 64 = 60 * (m / 60) / 64 by omega, show m % 64 = 60 * (m / 60) % 64 + m % 60 by omega]
        by_cases e : m % 60 < 63 - 60 * (m / 60) % 64
        · simp [e, show m % 60 < 60 by omega]
        · simp [show m % 60 - (63 - 60 * (m / 60) % 64) = 0 by omega, show m % 60 < 60 by omega]
      · rw [show m / 64 = 60 * (m / 60) / 64 + 1 by omega,
          show m % 64 = m % 60 - (63 - 60 * (m / 60) % 64) - 1 by omega,
          BitVec.getLsbD_of_ge _ _ (by omega)]
        simp [show m % 60 < 60 by omega, show m % 60 < 64 by omega,
          show ¬ m % 60 < 63 - 60 * (m / 60) % 64 by omega,
          show m % 60 - (63 - 60 * (m / 60) % 64) < 64 by omega,
          show ¬ m % 60 - (63 - 60 * (m / 60) % 64) = 0 by omega]
    · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [c]
  rw [← this, hn]
  exact hs.holds (len.trans hn)

theorem digits_zero (l : List Nat) : digits (l.map fun _ => PUT 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, digits, ih, GET_PUT]; rfl

theorem zero_holds {n : Nat} (hn : 2 ≤ n) : Holds ((List.range n).map fun _ => PUT 0) n 0 ∧
    Holds ((List.range n).map fun i => PUT (if i = 0 then 64 else 0)) n 64 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have z : ∀ k, Holds ((List.range (k + 1)).map fun _ => PUT 0) (k + 1) 0 := fun k => by
    have := Small.holds (l := (List.range (k + 1)).map fun _ => PUT 0) (n := k)
      (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; simp) (by simp)
    rwa [digits_zero] at this
  refine ⟨z _, ?_⟩
  have := (z n).cons (x := PUT 64) (by simp)
  rw [List.range_succ_eq_map]
  simpa [Function.comp_def] using this

/-! ## The end of the inversion -/

theorem subtract_spec (d : List Word) : ∀ (p : List Word) (β : Int), p.length = d.length → Small d →
    Small (p.map PUT) → β = 0 ∨ β = -1 →
    (subtract (word β) d p).1.length = d.length ∧ Small (subtract (word β) d p).1 ∧
    ∃ β' : Int, (β' = 0 ∨ β' = -1) ∧ (subtract (word β) d p).2 = word β' ∧
      (digits (subtract (word β) d p).1 : Int) + 2 ^ (60 * d.length) * β' =
        digits d - digits (p.map PUT) + β := by
  induction d with
  | nil =>
    intro p β hl _ _ hβ
    obtain rfl : p = [] := by simpa using hl
    exact ⟨rfl, by simp [subtract, Small], β, hβ, rfl, by simp [subtract, digits]⟩
  | cons di d ih =>
    intro p β hl hd hp hβ
    match p, hl, hp with
    | pi :: p, hl, hp =>
      have h1 := hd di (by simp)
      have h2 := hp (PUT pi) (by simp)
      rw [GET_PUT] at h2
      set t : Int := (GET di).toNat - pi.toNat + β with ht
      have e : GET di - pi + word β = word t := by
        rw [ht, ← word_add, ← word_sub, word_of_toNat, word_of_toNat]
      obtain ⟨a, b, β', c1, c2, c3⟩ := ih p (t / 2 ^ 63) (by simpa using hl)
        (fun y hy => hd y (by simp [hy])) (fun y hy => hp y (by simp only [List.map_cons, List.mem_cons]; exact .inr hy))
        (by omega)
      have s : Symbol.sar (word t) 63 = word (t / 2 ^ 63) := sar_word (by omega) (by omega) 63
      simp only [subtract, e, s]
      refine ⟨by simpa using a, fun y hy => ?_, β', c1, c2, ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · rw [GET_PUT]; exact and_low60_lt _
        · exact b y hy
      · simp only [digits, List.map_cons, GET_PUT, and_low60, List.length_cons]
        have := low60_toNat t
        rw [show 60 * (d.length + 1) = 60 + 60 * d.length by ring, pow_add, mul_assoc]
        omega

theorem select_zero (d : List Word) : ∀ e : List Word, e.length = d.length →
    List.zipWith (fun di ei => ((di ^^^ ei) &&& word 0) ^^^ ei) d e = e ∧
    List.zipWith (fun di ei => ((di ^^^ ei) &&& word (-1)) ^^^ ei) d e = d := by
  induction d with
  | nil => intro e h; simpa using h
  | cons a d ih =>
    intro e h
    match e, h with
    | b :: e, h =>
      obtain ⟨x, y⟩ := ih e (by simpa using h)
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons, x, y, and_word_ones, and_word_zero]
      simp [word_zero, BitVec.xor_assoc]

theorem Small.bit {l : List Word} (h : Small l) {j b : Nat} (hj : j < l.length) (hb : 60 ≤ b) :
    (GET (l.getD j 0)).getLsbD b = false := by
  have := h (l.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  exact Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) hb))

/-- From limbs back to words. -/
theorem value_words {d : List Word} (hs : Small d) {w : Nat} (hw : w ≤ 9) (hl : 64 * w < 60 * d.length + 64)
    (hd : digits d < 2 ^ (64 * w)) :
    value ((List.range w).map fun i =>
      GET (d.getD (64 * i / 60) 0) >>> (64 * i % 60) |||
        if 64 * i / 60 + 1 < d.length then GET (d.getD (64 * i / 60 + 1) 0) <<< (60 - 64 * i % 60) else 0) =
      digits d := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [value_testBit]
  by_cases c : m / 64 < w
  · rw [getD_range _ c, hs.testBit, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    by_cases e : 64 * (m / 64) % 60 + m % 64 < 60
    · rw [show m / 60 = 64 * (m / 64) / 60 by omega, show m % 60 = 64 * (m / 64) % 60 + m % 64 by omega]
      split_ifs <;>
        simp [show 64 * (m / 64) / 60 < d.length by omega, show m % 64 < 60 - 64 * (m / 64) % 60 by omega]
    · rw [hs.bit (by omega) (by omega), show m / 60 = 64 * (m / 64) / 60 + 1 by omega,
        show m % 60 = m % 64 - (60 - 64 * (m / 64) % 60) by omega]
      generalize GET (d.getD (64 * (m / 64) / 60 + 1) 0) = y
      split_ifs with f
      · rw [BitVec.getLsbD_shiftLeft]
        simp [f, show m % 64 < 64 by omega, show ¬ m % 64 < 60 - 64 * (m / 64) % 60 by omega]
      · simp [f]
  · rw [List.getD_eq_default _ _ (by simpa using c),
      Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- The end of the inversion: `f d / 64` modulo `p`, in `[0, p)`. -/
theorem finish_spec {F : Field} {p : Nat} (hF' : F = P384 ∨ F = P521) (hF : F.Good p) {z : Run} {n : Nat}
    {f d : Int} (hn : 2 ≤ n) (hf : Holds z.f n f) (unit : f = 1 ∨ f = -1) (hd : Holds z.d F.limbs d)
    (sd : |d| ≤ 32 * p) :
    (finish z F).length = F.words ∧ value (finish z F) < p ∧
      (p : Int) ∣ 64 * (value (finish z F) : Int) - f * d := by
  have sizes : F.words ≤ 9 ∧ 64 * F.words < 60 * F.limbs + 64 ∧ (p : Int) ≤ 2 ^ (64 * F.words) := by
    rw [← hF.p_holds.val]
    rcases hF' with rfl | rfl <;> decide +kernel
  have odd : (p : Int) % 2 = 1 := by
    have h : (2 : Int) ∣ F.inv.toNat * p + 1 := (dvd_pow_self 2 (by norm_num)).trans hF.inv
    rcases Int.emod_two_eq_zero_or_one p with e | e
    · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero e
      rw [hc, mul_left_comm] at h; omega
    · exact e
  have last : (⟨(1 - (GET (z.f.headD 0) &&& 2)) <<< 54, 1 <<< 59, 0, 0⟩ : Matrix) =
      words ⟨f * 2 ^ 54, 2 ^ 59, 0, 0⟩ := by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨x, l, a, e, hx, -, ea⟩ := hf.uncons
    have : GET x = word (f % 2 ^ 60) := by rw [← word_of_toNat (GET x)]; congr 1; omega
    rw [e, List.headD_cons, this]
    rcases unit with rfl | rfl <;> rfl
  have up := (update_some hF (T := ⟨f * 2 ^ 54, 2 ^ 59, 0, 0⟩) hd hF.p_holds
    (by rcases unit with rfl | rfl <;> simp [Mat.RowsLe] <;> norm_num) (by omega)
    (by rw [abs_le]; omega)).1
  have bd := montDiv_bounds (by omega : (0 : Int) < p) hF.inv (f * 2 ^ 54 * d + 2 ^ 59 * p)
  have dv := montDiv_dvd hF.inv (f * 2 ^ 54 * d + 2 ^ 59 * p)
  simp only at up
  generalize montDiv p F.inv.toNat 60 (f * 2 ^ 54 * d + 2 ^ 59 * p) = D at up bd dv
  rw [abs_le] at sd
  have rD : 0 ≤ D ∧ D < 2 * p := by rcases unit with rfl | rfl <;> omega
  have dD : (p : Int) ∣ 64 * D - f * d := by
    apply odd_dvd_of_dvd_pow_mul odd 54
    convert dv.add (dvd_mul_left (p : Int) (2 ^ 59)) using 1; ring
  obtain ⟨hp, -, room, two⟩ := hF
  obtain ⟨k, hk⟩ : ∃ m, F.limbs = m + 1 := ⟨F.limbs - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel] at room
  simp only [finish, last]
  generalize (update z.d (F.p.map PUT) (words ⟨f * 2 ^ 54, 2 ^ 59, 0, 0⟩) (some F)).1 = dl at up
  have ld := up.length
  have lp : F.p.length = dl.length := by simpa [ld] using hp.length
  rw [hk] at up hp
  obtain ⟨s1, v1⟩ := up.small rD.1 (by omega)
  obtain ⟨s2, v2⟩ := hp.small (by omega) (by omega)
  obtain ⟨le, se, β, hβ, eβ, ve⟩ := subtract_spec dl F.p 0 lp s1 s2 (.inl rfl)
  rw [word_zero] at le se eβ ve
  have lt : (digits (subtract 0 dl F.p).1 : Int) < 2 ^ (60 * dl.length) := by
    rw [← le]; exact_mod_cast se.lt
  obtain ⟨z0, z1⟩ := select_zero dl _ le
  have pw : ((2 ^ (64 * F.words) : Nat) : Int) = 2 ^ (64 * F.words) := by push_cast; rfl
  refine ⟨by simp, ?_⟩
  rw [eβ, ← ld]
  rcases hβ with rfl | rfl
  · rw [z0, ← le, value_words se sizes.1 (by omega) (by omega)]
    refine ⟨by omega, ?_⟩
    convert dD.sub (dvd_mul_left (p : Int) 64) using 1
    have : (digits (subtract 0 dl F.p).1 : Int) = D - p := by omega
    rw [this]; ring
  · rw [z1, value_words s1 sizes.1 (by omega) (by omega), v1]
    exact ⟨by omega, dD⟩

end Symbol
