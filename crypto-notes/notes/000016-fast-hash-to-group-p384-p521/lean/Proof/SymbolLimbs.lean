import Spec.Symbol
import NistP.Inversion.InverseWord
import NistP.Inversion.Inverse
import NistP.Inversion.SymbolDefs

/-!
# Limbs and double words of the symbol routine
-/
namespace Symbol
open NistP.Inversion

/-! ## Double words -/

/-- The double word that holds an integer modulo `2^128`. -/
def wide (a : Int) : Wide := BitVec.ofInt 128 a

theorem wide_toNat (a : Int) : ((wide a).toNat : Int) = a % 2 ^ 128 := by
  unfold wide; rw [BitVec.toNat_ofInt]; omega

theorem wide_add (a b : Int) : wide a + wide b = wide (a + b) := (BitVec.ofInt_add a b).symm
theorem wide_mul (a b : Int) : wide a * wide b = wide (a * b) := (BitVec.ofInt_mul a b).symm

theorem smul_eq (x y : Word) : smul x y = wide (x.toInt * y.toInt) := by
  rw [← wide_mul]; rfl

theorem setWidth_eq (x : Word) : x.setWidth 128 = wide x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := wide_toNat x.toNat; have := x.isLt
  rw [BitVec.toNat_setWidth]; omega

theorem umul_eq (x y : Word) : umul x y = wide (x.toNat * y.toNat) := by
  rw [umul, setWidth_eq, setWidth_eq, wide_mul]

theorem low_wide (a : Int) : low (wide a) = word a := by
  apply BitVec.eq_of_toNat_eq
  have := wide_toNat a; have := word_toNat a
  rw [low, BitVec.toNat_setWidth]; omega

theorem low_shift (a : Int) : low (wide a >>> 60) = word (a / 2 ^ 60) := by
  apply BitVec.eq_of_toNat_eq
  have := wide_toNat a; have := word_toNat (a / 2 ^ 60)
  rw [low, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem wide_sar {a : Int} (h1 : -2 ^ 127 ≤ a) (h2 : a < 2 ^ 127) :
    (wide a).sshiftRight 60 = wide (a / 2 ^ 60) := by
  have e : (wide a).toInt = a := by
    have := wide_toNat a
    rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  rw [← BitVec.ofInt_toInt (x := (wide a).sshiftRight 60), BitVec.toInt_sshiftRight, e,
    Int.shiftRight_eq_div_pow]
  rfl

theorem and_low60 (a : Int) : word a &&& LOW60 = word (a % 2 ^ 60) :=
  word_and_low a (n := 60) (by norm_num)

theorem low60_toNat (a : Int) : ((word (a % 2 ^ 60)).toNat : Int) = a % 2 ^ 60 := by
  have := word_toNat (a % 2 ^ 60); omega

@[simp] theorem GET_PUT (x : Word) : GET (PUT x) = x := by
  rw [GET, PUT, BitVec.xor_comm x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem toInt_of_lt {x : Word} (h : x.toNat < 2 ^ 60) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega

theorem toInt_range (x : Word) : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega

/-! ## Limbs -/

/-- The integer that stored limbs stand for. -/
def val : List Word → Int
  | [] => 0
  | [x] => (GET x).toInt
  | x :: l => (GET x).toNat + 2 ^ 60 * val l

/-- All limbs but the last are below `2^60`. -/
def Limbs : List Word → Prop
  | [] => True
  | [_] => True
  | x :: l => (GET x).toNat < 2 ^ 60 ∧ Limbs l

/-- `l` holds `a` in `n` limbs. -/
structure Holds (l : List Word) (n : Nat) (a : Int) : Prop where
  length : l.length = n
  limbs : Limbs l
  val : val l = a

theorem val_cons {x : Word} {l : List Word} (h : Limbs (x :: l)) :
    val (x :: l) = (GET x).toInt + 2 ^ 60 * val l ∧ Limbs l := by
  cases l with
  | nil => simp [val, Limbs]
  | cons y l => exact ⟨by rw [toInt_of_lt h.1]; rfl, h.2⟩

theorem Holds.cons {x : Word} {l : List Word} {n : Nat} {a : Int} (hx : (GET x).toNat < 2 ^ 60)
    (h : Holds l (n + 1) a) : Holds (x :: l) (n + 2) ((GET x).toNat + 2 ^ 60 * a) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases l with
  | nil => simp at h1
  | cons y l => exact ⟨by simpa using h1, ⟨hx, h2⟩, by rw [← h3]; rfl⟩

theorem Holds.single {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) : Holds [PUT (word a)] 1 a :=
  ⟨rfl, trivial, by simp [Symbol.val, word_toInt h1 h2]⟩

theorem Holds.uncons {l : List Word} {n : Nat} {a : Int} (h : Holds l (n + 2) a) :
    ∃ x l' a', l = x :: l' ∧ (GET x).toNat < 2 ^ 60 ∧ Holds l' (n + 1) a' ∧
      a = (GET x).toNat + 2 ^ 60 * a' := by
  obtain ⟨h1, h2, h3⟩ := h
  match l, h1, h2, h3 with
  | x :: y :: l, h1, h2, h3 => exact ⟨x, y :: l, _, rfl, h2.1, ⟨by simpa using h1, h2.2, rfl⟩, h3.symm⟩

theorem Holds.one {l : List Word} {a : Int} (h : Holds l 1 a) : ∃ x, l = [x] ∧ a = (GET x).toInt := by
  obtain ⟨h1, -, h3⟩ := h
  match l, h1, h3 with
  | [x], _, h3 => exact ⟨x, rfl, h3.symm⟩

/-! ## One row of the update -/

/-- One of the two numbers of `updateLoop`. -/
def row (u v j : Word) (x : Wide) : List Word → List Word → List Word → List Word
  | ai :: a, bi :: b, p =>
    let x := x.sshiftRight 60 + smul u (GET ai) + smul v (GET bi) + umul j (p.headD 0)
    PUT (low x &&& LOW60) :: row u v j x a b p.tail
  | _, _, _ => [PUT (low (x >>> 60))]

theorem updateLoop_eq (m : Matrix) (j k : Word) (a : List Word) : ∀ (x y : Wide) (b p : List Word),
    updateLoop m j k x y a b p = (row m.u m.v j x a b p, row m.q m.r k y a b p) := by
  induction a with
  | nil => intro x y b p; simp [updateLoop, row]
  | cons ai a ih =>
    intro x y b p
    cases b with
    | nil => simp [updateLoop, row]
    | cons bi b => simp [updateLoop, row, ih]

/-- The first `n` plain limbs of `p`. -/
def plain : Nat → List Word → Int
  | 0, _ => 0
  | n + 1, p => (p.headD 0).toNat + 2 ^ 60 * plain n p.tail

theorem plain_eq {n : Nat} : ∀ {p : List Word} {P : Int}, Holds (p.map PUT) (n + 1) P → 0 ≤ P →
    plain (n + 1) p = P := by
  induction n with
  | zero =>
    intro p P h h0
    obtain ⟨x, e, rfl⟩ := h.one
    obtain ⟨y, rfl, rfl⟩ : ∃ y, p = [y] ∧ PUT y = x := by simpa using e
    have := y.isLt
    simp only [GET_PUT, plain, List.headD_cons, mul_zero, add_zero] at h0 ⊢
    rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢; split_ifs at h0 ⊢ <;> omega
  | succ n ih =>
    intro p P h h0
    obtain ⟨x, l, a, e, hx, hl, rfl⟩ := h.uncons
    cases p with
    | nil => simp at e
    | cons y p =>
      obtain ⟨rfl, rfl⟩ : PUT y = x ∧ p.map PUT = l := by simpa using e
      rw [GET_PUT] at *
      rw [plain, List.tail_cons, ih hl (by omega)]; rfl

theorem products_le {u v : Int} (h : |u| + |v| ≤ 2 ^ 60) (x y : Word) :
    |u * x.toInt + v * y.toInt| ≤ 2 ^ 60 * 2 ^ 63 := by
  have := toInt_range x; have := toInt_range y
  exact abs_row_le h (by rw [abs_le]; omega) (by rw [abs_le]; omega)

theorem umul_le {j : Word} (hj : j.toNat < 2 ^ 60) (y : Word) :
    (0 : Int) ≤ j.toNat * y.toNat ∧ (j.toNat * y.toNat : Int) ≤ 2 ^ 60 * 2 ^ 64 := by
  have := y.isLt
  refine ⟨by positivity, ?_⟩
  exact_mod_cast Nat.mul_le_mul hj.le this.le

theorem row_holds {u v j : Word} (h : |u.toInt| + |v.toInt| ≤ 2 ^ 60) (hj : j.toNat < 2 ^ 60)
    (a : List Word) : ∀ (b p : List Word) (X R : Int), b.length = a.length → Limbs a → Limbs b →
      |X| ≤ 2 ^ 125 →
      R = X / 2 ^ 60 + (u.toInt * val a + v.toInt * val b + j.toNat * plain a.length p) →
      -2 ^ (60 * a.length + 63) ≤ R → R < 2 ^ (60 * a.length + 63) →
      Holds (row u v j (wide X) a b p) (a.length + 1) R := by
  induction a with
  | nil =>
    intro b p X R hl _ _ _ hR h1 h2
    obtain rfl : b = [] := by simpa using hl
    simp only [val, plain, List.length_nil, mul_zero, add_zero, zero_add] at hR h1 h2
    subst hR
    simp only [row, low_shift]
    exact Holds.single h1 h2
  | cons ai a ih =>
    intro b p X R hl ha hb hX hR h1 h2
    cases b with
    | nil => simp at hl
    | cons bi b =>
      obtain ⟨va, la⟩ := val_cons ha
      obtain ⟨vb, lb⟩ := val_cons hb
      have p1 := products_le h (GET ai) (GET bi)
      have p2 := umul_le hj (p.headD 0)
      rw [abs_le] at hX p1
      simp only [row, wide_sar (a := X) (by omega) (by omega), smul_eq, umul_eq, wide_add, low_wide,
        and_low60]
      set X' := X / 2 ^ 60 + u.toInt * (GET ai).toInt + v.toInt * (GET bi).toInt +
        j.toNat * (p.headD 0).toNat with hX'
      set S := u.toInt * val a + v.toInt * val b + j.toNat * plain a.length p.tail with hS
      have e : R = X' + 2 ^ 60 * S := by
        rw [hR, va, vb, List.length_cons, plain, hX', hS]; ring
      have pw : (2 : Int) ^ (60 * (ai :: a).length + 63) = 2 ^ 60 * 2 ^ (60 * a.length + 63) := by
        rw [List.length_cons, ← pow_add]; congr 1; ring
      rw [pw] at h1 h2
      have := (ih b p.tail X' (X' / 2 ^ 60 + S) (by simpa using hl) la lb (by rw [abs_le]; omega) rfl
        (by omega) (by omega)).cons (x := PUT (word (X' % 2 ^ 60)))
        (by have := low60_toNat X'; rw [GET_PUT]; omega)
      rw [GET_PUT, low60_toNat] at this
      convert this using 1
      omega

/-- A row from its first limb on. -/
theorem row_start {u v : Int} {j : Word} (h : |u| + |v| ≤ 2 ^ 60) (hj : j.toNat < 2 ^ 60)
    {a b : List Word} (p : List Word) {n : Nat} {A B R : Int} (ha : Holds a (n + 1) A)
    (hb : Holds b (n + 1) B) (hR : 2 ^ 60 * R = u * A + v * B + j.toNat * plain (n + 1) p)
    (s : |R| < 2 ^ (60 * n + 63)) :
    Holds (row (word u) (word v) j (smul (word u) (GET (a.headD 0)) + smul (word v) (GET (b.headD 0)) +
      umul j (p.headD 0)) a.tail b.tail p.tail) (n + 1) R := by
  have := abs_nonneg u; have := abs_nonneg v
  have := le_abs_self u; have := le_abs_self v; have := neg_abs_le u; have := neg_abs_le v
  have eu : (word u).toInt = u := word_toInt (by omega) (by omega)
  have ev : (word v).toInt = v := word_toInt (by omega) (by omega)
  obtain ⟨la, ma, rfl⟩ := ha
  obtain ⟨lb, mb, rfl⟩ := hb
  match a, b, la, lb, ma, mb with
  | a0 :: a, b0 :: b, la, lb, ma, mb =>
    obtain ⟨va, ma⟩ := val_cons ma
    obtain ⟨vb, mb⟩ := val_cons mb
    obtain rfl : a.length = n := by simpa using la
    have p1 := products_le h (GET a0) (GET b0)
    have p2 := umul_le hj (p.headD 0)
    rw [abs_le] at p1
    rw [abs_lt] at s
    simp only [List.headD_cons, List.tail_cons, smul_eq, umul_eq, wide_add, eu, ev]
    refine row_holds (by rwa [eu, ev]) hj a b p.tail _ R (by simpa using lb) ma mb
      (by rw [abs_le]; omega) ?_ s.1.le s.2
    rw [eu, ev]
    rw [va, vb, plain] at hR
    generalize hS : u * val a + v * val b + j.toNat * plain a.length p.tail = S
    generalize hX : u * (GET a0).toInt + v * (GET b0).toInt + j.toNat * (p.headD 0).toNat = X
    have : 2 ^ 60 * R = X + 2 ^ 60 * S := by rw [hR, ← hS, ← hX]; ring
    omega

end Symbol
