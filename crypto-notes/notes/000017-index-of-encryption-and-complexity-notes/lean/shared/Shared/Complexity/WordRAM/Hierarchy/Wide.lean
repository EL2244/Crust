import Shared.Complexity.WordRAM.Hierarchy.Stack
import Shared.Complexity.Definitions.WordRAM

/-! # Arithmetic on a constant number of digits, in constant time -/

namespace Complexity.WordRAM.Stack

variable {α : Type} {S : Setting α} {f g h s : α → ℕ} {c : ℕ}

/-- Every digit of `f` is simple. -/
def Wide (S : Setting α) (f : α → ℕ) : Prop := ∀ i, Simple S fun a => f a / S.base a ^ i % S.base a

/-- `f` has at most `c` digits. -/
abbrev Below (S : Setting α) (c : ℕ) (f : α → ℕ) : Prop := ∀ᶠ a in S.filter, f a < S.base a ^ c

theorem Below.high (h : Below S (c + 1) f) : Below S c fun a => f a / S.base a :=
  Filter.Eventually.mono h fun a h => (Nat.div_lt_iff_lt_mul (S.base_pos a)).2 h

theorem Wide.congr (h : Wide S f) (eq : ∀ᶠ a in S.filter, g a = f a) : Wide S g :=
  fun i => (h i).congr (eq.mono fun _ h => by rw [h])
theorem Wide.of_eq (h : Wide S f) (eq : ∀ a, g a = f a) : Wide S g := h.congr (.of_forall eq)
theorem Wide.low (h : Wide S f) : Simple S fun a => f a % S.base a := (h 0).of_eq (by simp)
theorem Wide.high (h : Wide S f) : Wide S fun a => f a / S.base a :=
  fun i => (h (i + 1)).of_eq fun _ => by rw [Nat.div_div_eq_div_mul, pow_succ']

theorem Wide.coinduct (R : (α → ℕ) → Prop) (start : R f)
    (step : ∀ f, R f → (Simple S fun a => f a % S.base a) ∧ R fun a => f a / S.base a) : Wide S f := by
  intro i
  induction i generalizing f with
  | zero => exact (step f start).1.of_eq (by simp)
  | succ i ih => exact (ih (step f start).2).of_eq fun _ => by rw [Nat.div_div_eq_div_mul, pow_succ']

theorem Simple.wide (h : Simple S f) : Wide S f := .coinduct (Simple S) h fun _ h => ⟨h.mod .base, h.div .base⟩

theorem Test.wide {p : α → Prop} [∀ a, Decidable (p a)] (h : Test S p) (hf : Wide S f) (hg : Wide S g) :
    Wide S fun a => if p a then f a else g a := fun i => (h.ite (hf i) (hg i)).of_eq fun a => by by_cases h : p a <;> simp [h]

/-- Multiplying by one digit and adding, with a carry. -/
theorem Wide.mulDigit_add (hf : Wide S f) (hs : Simple S s) (lt : ∀ᶠ a in S.filter, s a < S.base a) (hg : Wide S g) :
    Wide S fun a => f a * s a + g a := by
  refine .coinduct (fun u => ∃ f g k, Wide S f ∧ Wide S g ∧ Simple S k ∧ (∀ᶠ a in S.filter, k a < S.base a) ∧
    ∀ a, u a = f a * s a + g a + k a) ⟨f, g, _, hf, hg, .const 0, .of_forall S.base_pos, fun _ => rfl⟩ ?_
  rintro u ⟨f, g, k, hf, hg, hk, carry, eq⟩
  let t (a : α) := f a % S.base a * s a + g a % S.base a + k a
  have small : ∀ᶠ a in S.filter, t a < S.base a * S.base a := by
    filter_upwards [lt, carry] with a lt carry
    have := Nat.mod_lt (g a) (S.base_pos a)
    have lt' := Nat.mod_lt (f a) (S.base_pos a)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_one.2 (S.base_pos a)
    have : f a % S.base a * s a ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    have : S.base a * S.base a = b * b + 2 * b + 1 := by rw [hb]; ring
    dsimp only [t]
    omega
  have le := S.le_cap 2 (by omega) (small.mono fun _ h => h.le.trans_eq (pow_two _).symm)
  have ht : Simple S t := .op .add (.op .add (.op .mul hf.low hs (le.mono fun _ h => (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans h)))
    hg.low (le.mono fun _ h => (Nat.le_add_right ..).trans h)) hk le
  have split (a) : u a = t a + S.base a * (f a / S.base a * s a + g a / S.base a) := by
    rw [eq]
    conv_lhs => rw [← Nat.mod_add_div (f a) (S.base a), ← Nat.mod_add_div (g a) (S.base a)]
    dsimp only [t]
    ring
  exact ⟨(ht.mod .base).of_eq fun a => by rw [split, Nat.add_mul_mod_self_left], _, _, _, hf.high, hg.high, ht.div .base,
    small.mono fun _ => Nat.div_lt_of_lt_mul, fun a => by
      dsimp only; rw [split, Nat.add_mul_div_left _ _ (S.base_pos a), Nat.add_comm]⟩

theorem Wide.add (hf : Wide S f) (hg : Wide S g) : Wide S fun a => f a + g a :=
  (hf.mulDigit_add (.const 1) (S.large 2) hg).of_eq (by simp)

theorem Wide.mul (hf : Wide S f) (hg : Wide S g) : Wide S fun a => f a * g a := by
  refine .coinduct (fun u => ∃ g h, Wide S g ∧ Wide S h ∧ ∀ a, u a = f a * g a + h a) ⟨g, _, hg, (Simple.const 0).wide, fun _ => rfl⟩ ?_
  rintro u ⟨g, h, hg, hh, eq⟩
  have row := hf.mulDigit_add hg.low (.of_forall fun a => Nat.mod_lt _ (S.base_pos a)) hh
  have split (a) : u a = f a * (g a % S.base a) + h a + S.base a * (f a * (g a / S.base a)) := by
    rw [eq]
    conv_lhs => rw [← Nat.mod_add_div (g a) (S.base a)]
    ring
  exact ⟨row.low.of_eq fun a => by rw [split, Nat.add_mul_mod_self_left], _, _, hg.high, row.high, fun a => by
    dsimp only; rw [split, Nat.add_mul_div_left _ _ (S.base_pos a), Nat.add_comm]⟩

theorem Wide.pow (c : ℕ) : Wide S fun a => S.base a ^ c := by
  induction c with
  | zero => exact (Simple.const 1).wide
  | succ c ih => exact ih.mul Simple.base.wide

theorem Wide.of_digits (h : ∀ i < c, Simple S fun a => f a / S.base a ^ i % S.base a) : Wide S fun a => f a % S.base a ^ c := by
  induction c with
  | zero => exact (Simple.const 0).wide.of_eq fun _ => Nat.mod_one _
  | succ c ih =>
    exact ((ih fun i lt => h i (by omega)).add ((Wide.pow c).mul (h c c.lt_succ_self).wide)).of_eq fun _ => Nat.mod_pow_succ

theorem Wide.cut (h : Wide S f) (c : ℕ) : Wide S fun a => f a % S.base a ^ c := .of_digits fun i _ => h i

theorem Wide.lt (hf : Wide S f) (hg : Wide S g) (bf : Below S c f) (bg : Below S c g) : Test S fun a => f a < g a := by
  induction c generalizing f g with
  | zero => exact (Test.lt (.const 0) (.const 0)).congr ((bf.and bg).mono fun _ h => by simp only [pow_zero] at h; omega)
  | succ c ih =>
    refine ((ih hf.high hg.high bf.high bg.high).not.and
      ((ih hg.high hf.high bg.high bf.high).not.and (.lt hf.low hg.low)).not).not.congr (.of_forall fun a => ?_)
    have := @Nat.lt_of_div_lt_div (f a) (g a) (S.base a)
    have := @Nat.lt_of_div_lt_div (g a) (f a) (S.base a)
    have := Nat.mod_add_div (f a) (S.base a)
    have := Nat.mod_add_div (g a) (S.base a)
    have : f a / S.base a = g a / S.base a → S.base a * (f a / S.base a) = S.base a * (g a / S.base a) := congrArg _
    generalize f a / S.base a = u, g a / S.base a = v at *
    omega

theorem Wide.sub (hf : Wide S f) (hg : Wide S g) (bf : Below S c f) (le : ∀ a, g a ≤ f a) : Wide S fun a => f a - g a := by
  have ones (c : ℕ) : ∃ u, Wide S u ∧ ∀ a, S.base a ^ c = u a + 1 := by
    induction c with
    | zero => exact ⟨_, (Simple.const 0).wide, fun _ => rfl⟩
    | succ c ih =>
      obtain ⟨u, hu, eq⟩ := ih
      exact ⟨_, (hu.mul Simple.base.wide).add (Simple.base.sub (.const 1)).wide, fun a => by
        have := S.base_pos a; rw [pow_succ, eq, Nat.add_one_mul]; omega⟩
  obtain ⟨u, hu, eq⟩ := ones c
  refine ((hf.add (hu.mul hg)).cut c).congr (Filter.Eventually.mono bf fun a lt => ?_)
  rw [show f a + u a * g a = f a - g a + S.base a ^ c * g a by have := le a; rw [eq, Nat.add_one_mul]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem Wide.simple (hf : Wide S f) (bf : Below S c f) (le : ∀ᶠ a in S.filter, f a ≤ (S.env a).cap) : Simple S f := by
  induction c generalizing f with
  | zero => exact (Simple.const 0).congr (Filter.Eventually.mono bf fun _ => Nat.lt_one_iff.1)
  | succ c ih =>
    exact (Simple.op .add hf.low (.op .mul .base (ih hf.high bf.high (le.mono fun _ => (Nat.div_le_self ..).trans))
      (le.mono fun _ => (Nat.mul_div_le ..).trans)) (le.mono fun _ => (Nat.mod_add_div ..).trans_le)).of_eq
      fun _ => (Nat.mod_add_div ..).symm

theorem below_pow {k : ℕ} (lt : k < c) : Below S c fun a => S.base a ^ k := (S.large 2).mono fun _ two => Nat.pow_lt_pow_right two lt

theorem Below.of_le (h : Below S c f) (le : ∀ a, g a ≤ f a) : Below S c g := Filter.Eventually.mono h fun a => (le a).trans_lt

/-- A long number, cut off at a small power of the base. -/
theorem Wide.clip (hf : Wide S f) (bf : Below S c f) (k : ℕ) (hk : k ≤ 3) : Simple S fun a => min (f a) (S.base a ^ k) := by
  have test := hf.lt (c := c + k + 1) (.pow k) ((bf.and (below_pow (by omega))).mono fun _ h => h.1.trans h.2) (below_pow (by omega))
  exact Wide.simple ((test.wide hf (.pow k)).of_eq fun _ => by split_ifs <;> omega) (bf.of_le fun _ => min_le_left ..)
    (S.le_cap k hk (.of_forall fun _ => min_le_right ..))

theorem min_div_of_short {P r g : ℕ} (short : g < P ^ 2) : min (r / g) P = min (min r (P ^ 3) / min g (P ^ 2)) P := by
  rw [min_eq_left short.le]
  rcases Nat.le_total r (P ^ 3) with le | le
  · rw [min_eq_left le]
  rcases Nat.eq_zero_or_pos g with rfl | pos
  · simp
  have : P ≤ P ^ 3 / g := (Nat.le_div_iff_mul_le pos).2 ((Nat.mul_le_mul_left P short.le).trans_eq (by ring))
  rw [min_eq_right le, min_eq_right this, min_eq_right (this.trans (Nat.div_le_div_right le))]

/-- Dropping the last digits of a dividend and of a long divisor raises a digit of the quotient by at most 1. -/
theorem min_div_of_long {P r g : ℕ} (pos : 0 < P) (long : P ^ 2 ≤ g) :
    min (r / g) P = if r < min (r / P / (g / P)) P * g then min (r / P / (g / P)) P - 1 else min (r / P / (g / P)) P := by
  have large : P ≤ g / P := (Nat.le_div_iff_mul_le pos).2 (pow_two P ▸ long)
  have gpos : 0 < g := (Nat.pow_pos pos).trans_le long
  have upper : r / g ≤ r / P / (g / P) := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left (Nat.mul_div_le ..) (Nat.mul_pos pos (pos.trans_le large))
  have fits := (Nat.le_div_iff_mul_le (pos.trans_le large)).1 (min_le_left (r / P / (g / P)) P)
  obtain ⟨q, hq⟩ : ∃ q, q = min (r / P / (g / P)) P := ⟨_, rfl⟩
  rw [← hq] at fits ⊢
  have lower : q - 1 ≤ r / g := by
    rcases q with _ | q
    · exact Nat.zero_le _
    refine (Nat.le_div_iff_mul_le gpos).2 ?_
    have : q * (g / P + 1) ≤ r / P := by rw [Nat.add_one_mul] at fits; rw [Nat.mul_add_one]; omega
    calc q * g ≤ q * (P * (g / P + 1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ g pos).le
      _ = P * (q * (g / P + 1)) := by ring
      _ ≤ r := (Nat.mul_le_mul_left P this).trans (Nat.mul_div_le ..)
  simp only [← Nat.div_lt_iff_lt_mul gpos]
  split_ifs <;> omega

theorem Wide.divDigit (hf : Wide S f) (hg : Wide S g) (bf : Below S c f) (bg : Below S c g) :
    Simple S fun a => min (f a / g a) (S.base a) := by
  induction c generalizing f g with
  | zero => exact (Simple.const 0).congr (Filter.Eventually.mono bf fun _ h => by simp [Nat.lt_one_iff.1 h])
  | succ c ih =>
    have guess := ih hf.high hg.high bf.high bg.high
    have tooBig := hf.lt (c := c + 1 + 1) (guess.wide.mul hg) ((bf.and (below_pow (by omega))).mono fun _ h => h.1.trans h.2)
      (Filter.Eventually.mono bg fun a h => (Nat.mul_lt_mul_of_le_of_lt (min_le_right ..) h (S.base_pos a)).trans_eq (pow_succ' ..).symm)
    have square := (Wide.pow (S := S) 2).simple (below_pow (c := 3) (by omega)) (S.le_cap 2 (by omega) (.of_forall fun _ => le_rfl))
    refine ((Test.lt (hg.clip bg 2 (by omega)) square).ite (((hf.clip bf 3 le_rfl).div (hg.clip bg 2 (by omega))).min .base)
      (tooBig.ite (guess.sub (.const 1)) guess)).of_eq fun a => ?_
    rcases Nat.lt_or_ge (g a) (S.base a ^ 2) with short | long
    · exact (min_div_of_short short).trans (ite_eq_left (by omega)).symm
    · exact (min_div_of_long (S.base_pos a) long).trans (ite_eq_right (by omega)).symm

/-- Long division. -/
theorem Wide.div (hf : Wide S f) (hg : Wide S g) (bf : Below S c f) (bg : Below S c g) : Wide S fun a => f a / g a := by
  suffices ∀ k {f : α → ℕ}, Wide S f → Below S c f → Below S k f → Wide S fun a => f a / g a from this c hf bf bf
  intro k
  induction k with
  | zero => exact fun _ _ bf => (Simple.const 0).wide.congr (Filter.Eventually.mono bf fun _ h => by simp [Nat.lt_one_iff.1 h])
  | succ k ih =>
    intro f hf bf bf'
    have top : Wide S fun a => S.base a * (f a / g a / S.base a) :=
      (Simple.base.wide.mul (ih hf.high (bf.of_le fun _ => Nat.div_le_self ..) bf'.high)).of_eq fun _ => by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (g _)]
    have rest := hf.sub (hg.mul top) bf fun a => (Nat.mul_le_mul_left _ (Nat.mul_div_le ..)).trans (Nat.mul_div_le ..)
    refine (top.add (rest.divDigit hg (bf.of_le fun _ => Nat.sub_le ..) bg).wide).of_eq fun a => ?_
    rw [Nat.sub_mul_div, ← Nat.mod_def, min_eq_left (Nat.mod_lt _ (S.base_pos a)).le, Nat.div_add_mod]

theorem Simple.two_pow (hs : Simple S s) (c : ℕ) : Wide S fun a => 2 ^ Min.min (s a) (c * (S.env a).bits) := by
  induction c generalizing s with
  | zero => exact (Simple.const 1).wide.of_eq (by simp)
  | succ c ih =>
    refine ((Simple.op .shiftRight .base (Simple.bits.sub hs) (Simple.base.le.mono fun _ => (Nat.shiftRight_le ..).trans)).wide.mul
      (ih (hs.sub .bits))).of_eq fun a => ?_
    rw [NatOp.eval, Nat.shiftRight_eq_div_pow, Setting.base, Nat.pow_div (Nat.sub_le ..) Nat.two_pos, ← pow_add, Nat.add_one_mul]
    exact congrArg _ (by omega)

theorem below_word (u : ∀ a, BitVec (c * (S.env a).bits)) : Below S c fun a => (u a).toNat :=
  .of_forall fun a => (u a).isLt.trans_eq (pow_mul' ..)

/-- Every operation of the word RAM on words of `c` digits takes constant time. -/
theorem Wide.wordOp (o : Op) {u v : ∀ a, BitVec (c * (S.env a).bits)} (hu : Wide S fun a => (u a).toNat)
    (hv : Wide S fun a => (v a).toNat) : Wide S fun a => (o.eval (u a) (v a)).toNat := by
  have modulus (a) : 2 ^ (c * (S.env a).bits) = S.base a ^ c := pow_mul' ..
  have cut {f : α → ℕ} (h : Wide S f) : Wide S fun a => f a % 2 ^ (c * (S.env a).bits) := (h.cut c).of_eq fun a => by rw [modulus]
  have quotient := hu.div hv (below_word u) (below_word v)
  have power : Wide S fun a => 2 ^ min (v a).toNat (c * (S.env a).bits) :=
    ((hv.clip (below_word v) 2 (by omega)).two_pow c).congr ((S.large c).mono fun a le => congrArg _ (by
      have : c * (S.env a).bits ≤ S.base a ^ 2 := pow_two (S.base a) ▸ Nat.mul_le_mul le Nat.lt_two_pow_self.le
      omega))
  cases o with
  | add => exact (cut (hu.add hv)).of_eq fun _ => BitVec.toNat_add ..
  | sub =>
    exact (cut (((Wide.pow c).sub hv (below_pow c.lt_succ_self) fun a => (v a).isLt.le.trans_eq (modulus a)).add hu)).of_eq
      fun a => by rw [← modulus]; exact BitVec.toNat_sub ..
  | mul => exact (cut (hu.mul hv)).of_eq fun _ => BitVec.toNat_mul ..
  | div => exact quotient.of_eq fun _ => BitVec.toNat_udiv
  | mod =>
    exact (hu.sub (hv.mul quotient) (below_word u) fun _ => Nat.mul_div_le ..).of_eq fun _ => BitVec.toNat_umod.trans (Nat.mod_def ..)
  | and | or | xor =>
    intro i
    have digit (o : NatOp) {f : α → ℕ} (eq : ∀ a, f a % S.base a =
        o.eval ((u a).toNat / S.base a ^ i % S.base a) ((v a).toNat / S.base a ^ i % S.base a)) : Simple S fun a => f a % S.base a :=
      (Simple.op o (hu i) (hv i) (S.le_cap_one (.of_forall fun a => eq a ▸ (Nat.mod_lt _ (S.base_pos a)).le))).of_eq eq
    first
      | refine digit .and fun a => ?_
        simp only [Op.eval, NatOp.eval, Setting.base, ← pow_mul, BitVec.toNat_and, Nat.and_div_two_pow, Nat.and_mod_two_pow]; done
      | refine digit .or fun a => ?_
        simp only [Op.eval, NatOp.eval, Setting.base, ← pow_mul, BitVec.toNat_or, Nat.or_div_two_pow, Nat.or_mod_two_pow]; done
      | refine digit .xor fun a => ?_
        simp only [Op.eval, NatOp.eval, Setting.base, ← pow_mul, BitVec.toNat_xor, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  | shiftLeft =>
    refine (cut (hu.mul power)).of_eq fun a => BitVec.toNat_shiftLeft.trans ?_
    rw [Nat.shiftLeft_eq]
    rcases Nat.le_total (v a).toNat (c * (S.env a).bits) with le | le
    · rw [min_eq_left le]
    · rw [min_eq_right le, Nat.mul_mod_left]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_mul_left ..))
  | shiftRight =>
    have above : Below S (c + 1) fun a => S.base a ^ c := below_pow c.lt_succ_self
    refine (hu.div power (above.of_le fun a => (u a).isLt.le.trans_eq (modulus a))
      (above.of_le fun a => (Nat.pow_le_pow_right Nat.two_pos (min_le_right ..)).trans_eq (modulus a))).of_eq
      fun a => (BitVec.toNat_ushiftRight ..).trans ?_
    rw [Nat.shiftRight_eq_div_pow]
    rcases Nat.le_total (v a).toNat (c * (S.env a).bits) with le | le
    · rw [min_eq_left le]
    · rw [min_eq_right le, Nat.div_eq_of_lt (u a).isLt, Nat.div_eq_of_lt ((u a).isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos le))]
  | less =>
    exact (cut ((hu.lt hv (below_word u) (below_word v)).ite (.const 1) (.const 0)).wide).of_eq fun a => by
      simp only [Op.eval, BitVec.lt_def]; split_ifs <;> rfl

end Complexity.WordRAM.Stack
