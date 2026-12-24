import WeightedVote.Circuits.Rules
import Shared.Complexity.Math.F2

/-!
# Counting

Any easy test of the number of true wires takes constant depth with majority gates, and logarithmic depth with gates of two
arguments. In the second case the wires are added up in a binary tree. Numbers are written in base 4 with the digits 0
to 5, so that a carry never travels more than one place and an addition takes constant depth.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset

/-! ## Addition without long carries -/

/-- A number in base 4, with the digits 0 to 5. -/
abbrev Digits : Type := ℕ → Fin 6

namespace Digits

/-- The value of the lowest `k` digits. -/
def value (k : ℕ) (y : Digits) : ℕ := ∑ i ∈ range k, 4 ^ i * (y i).val

/-- The carry into the place `i`. -/
def carry (y z : Digits) (i : ℕ) : ℕ := if i = 0 then 0 else ((y (i - 1)).val + (z (i - 1)).val) / 4

/-- The sum of two numbers. -/
def add (y z : Digits) : Digits := fun i =>
  ⟨((y i).val + (z i).val) % 4 + carry y z i, by unfold carry; split_ifs <;> omega⟩

theorem value_add (y z : Digits) (k : ℕ) : value k (add y z) + 4 ^ k * carry y z k = value k y + value k z := by
  induction k with
  | zero => simp [value, carry]
  | succ k ih =>
    have next : carry y z (k + 1) = ((y k).val + (z k).val) / 4 := rfl
    have digit : (add y z k).val = ((y k).val + (z k).val) % 4 + carry y z k := rfl
    have split := congrArg (4 ^ k * ·) (Nat.mod_add_div ((y k).val + (z k).val) 4)
    simp only [value, sum_range_succ, next, digit, pow_succ] at ih split ⊢
    linarith

/-- A tree of additions finds the sum of its leaves, if `k` digits are enough for it. -/
theorem value_root {h k : ℕ} (y : Str h → Digits) (fits : ∑ v, value k (y v) < 4 ^ k) :
    value k (root add h y) = ∑ v, value k (y v) := by
  induction h with
  | zero => exact (Fintype.sum_subsingleton (fun v => value k (y v)) 0).symm
  | succ h ih =>
    have halves : ∑ v, value k (y v) = ∑ v, value k (y (Fin.snoc v 0)) + ∑ v, value k (y (Fin.snoc v 1)) := by
      rw [← (Fin.snocEquiv fun _ => F2).sum_comp, Fintype.sum_prod_type]
      exact F2.sum_univ _
    have sum := value_add (root add h fun v => y (Fin.snoc v 0)) (root add h fun v => y (Fin.snoc v 1)) k
    rw [ih _ (Nat.lt_of_add_right_lt (halves ▸ fits)), ih _ (Nat.lt_of_add_left_lt (halves ▸ fits)), ← halves] at sum
    rw [← Nat.mod_eq_of_lt fits, ← sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), root]

end Digits

namespace Shallow
variable {α : Type} {e : α → Tree} {B : Basis} {ι κ X : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
  [∀ a, Fintype (κ a)] {w : ∀ a, ι a → X a → Prop} {d : α → ℕ}

/-- **Any easy test of logarithmically many digits** is an OR of polynomially many ANDs. -/
theorem table {D : Type} [Coded D] [Fintype D] (z : ∀ a, X a → κ a → D) (test : ∀ a, (κ a → D) → Prop) (hκ : Listed e κ)
    (small : PBound e fun a => 2 ^ Fintype.card (κ a)) (few : B = .nc → ∃ c, ∀ a, Fintype.card (κ a) ≤ c * (d a + 1))
    (htest : PDec (ext e fun a => κ a → D) fun p => test p.1 p.2)
    (hz : Shallow (ext e fun a => κ a × D) B (fun p => w p.1) (fun p x => z p.1 x p.2.1 = p.2.2) fun p => d p.1) :
    Shallow e B w (fun a x => test a (z a x)) d := by
  refine congr (f := fun a x => ∃ y, test a y ∧ ∀ k, z a x k = y k) (any (hκ.tables small) (fun nc => ?_) <|
    (const htest).and <| all (by ptime) (fun nc => ?_) <|
      hz⟪fun p => ⟨p.1.1, p.2, p.1.2 p.2⟩⟫)
    fun a x => by simp [← funext_iff]
  · obtain ⟨c, few⟩ := few nc
    refine ⟨Nat.card D * c, fun a => ?_⟩
    rw [Nat.card_fun, mul_assoc, pow_mul, Nat.card_eq_fintype_card (α := κ a)]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (few a))
  · obtain ⟨c, few⟩ := few nc
    exact ⟨c, fun p => (Nat.card_eq_fintype_card.trans_le (few p.1)).trans Nat.lt_two_pow_self.le⟩

/-- A digit of a sum depends on four digits of the summands. -/
theorem addition {k : α → ℕ} : Shallow (ext e fun a => Fin (k a) × Fin 6) .nc
    (fun p (i : F2 × Fin (k p.1) × Fin 6) (y : F2 → Digits) => y i.1 i.2.1 = i.2.2)
    (fun p y => Digits.add (y 0) (y 1) p.2.1 = p.2.2) fun _ => 0 := by
  refine congr (table (κ := fun _ => F2 × Fin 2) (fun p (y : F2 → Digits) u => y u.1 (p.2.1.val - u.2.val))
    (fun p z => ((z (0, 0)).val + (z (1, 0)).val) % 4 +
      (if p.2.1.val = 0 then 0 else ((z (0, 1)).val + (z (1, 1)).val) / 4) = p.2.2.val)
    (.const _) (.const _) (fun _ => ⟨4, fun _ => le_rfl⟩) (by ptime) ?_) fun p y => Fin.ext_iff
  exact wire fun p => (p.2.1.1, ⟨p.1.2.1.val - p.2.1.2.val, (Nat.sub_le ..).trans_lt p.1.2.1.2⟩, p.2.2)

variable {v : ∀ a, κ a → X a → Prop} [∀ a k x, Decidable (v a k x)] {test : α → ℕ → Prop}

theorem count_tc (hκ : Listed e κ) (htest : PDec (ext e fun _ => ℕ) fun p => test p.1 p.2) :
    Shallow e .tc v (fun a x => test a #{k | v a k x}) d := by
  refine congr (f := fun a x => ∃ n : Fin (Fintype.card (κ a) + 1),
      test a n ∧ n.val ≤ #{k | v a k x} ∧ ¬n.val + 1 ≤ #{k | v a k x})
    (any (by ptime) .wide (and const (and (atLeast (by ptime) (by ptime)) (not (atLeast (by ptime) (by ptime))))))
    fun a x => ⟨fun h => ⟨⟨_, Nat.lt_succ_of_le (card_le_univ _)⟩, h, le_rfl, Nat.not_succ_le_self _⟩, ?_⟩
  rintro ⟨n, h, le, lt⟩
  rwa [show #{k | v a k x} = n by omega]

theorem count_nc (hκ : Listed e κ) (few : Basis.nc.CanRead κ d) (htest : PDec (ext e fun _ => ℕ) fun p => test p.1 p.2) :
    Shallow e .nc v (fun a x => test a #{k | v a k x}) d := by
  classical
  obtain ⟨h, leaf, c, hh, small, hleaf, facts⟩ := exists_leaves hκ few
  have cube := Listed.cube hh small
  -- Each leaf holds the number 0 or 1, and the root holds their sum.
  let y (a x) (u : Str (h a)) : Digits := fun i => if i = 0 ∧ ∃ k, leaf a u = some k ∧ v a k x then 1 else 0
  have sum (a x) : Digits.value (h a + 1) (root Digits.add (h a) (y a x)) = #{k | v a k x} := by
    have count : ∑ u, Digits.value (h a + 1) (y a x u) = #{k | v a k x} := by
      rw [card_filter, ← (facts a).1.sum_elim]
      refine sum_congr rfl fun u _ => ?_
      simp only [y, Digits.value, sum_range_succ']
      cases leaf a u <;> simp [apply_ite Fin.val]
    refine (Digits.value_root _ ?_).trans count
    calc _ ≤ Nat.card (κ a) := by rw [count, Nat.card_eq_fintype_card]; exact card_le_univ _
      _ ≤ 4 ^ h a := (facts a).2.1.trans (Nat.pow_le_pow_left (by decide) _)
      _ < _ := Nat.pow_lt_pow_succ (by decide)
  have leaves : Shallow (ext e fun a => Str (h a) × Fin (h a + 1) × Fin 6) .nc (fun p => v p.1)
      (fun p x => y p.1 x p.2.1 p.2.2.1 = p.2.2.2) fun p => d p.1 :=
    congr (ite (c := fun p x => p.2.2.1.val = 0 ∧ ∃ k, leaf p.1 p.2.1 = some k ∧ v p.1 k x)
      (and const (any (by ptime) (few.pull _) (and const (wire fun p => p.2))))
      (const (c := fun p => 1 = p.2.2.2)) (const (c := fun p => 0 = p.2.2.2))) fun p x => ite_eq_iff'
  have adder := tree (e := ext e fun a => Fin (h a + 1) × Fin 6) (κ := fun p => Fin (h p.1 + 1) × Fin 6)
    (h := fun p => h p.1) (k := fun p => p.2) (d := fun _ => 0) (fun _ => Digits.add) (fun _ i y => y i.1 = i.2)
    (by ptime) (by ptime) (small.pull _ ptree_ext) .var addition
  refine congr (table (fun a x (i : Fin (h a + 1)) => root Digits.add (h a) (y a x) i)
    (fun a z => test a (∑ i, 4 ^ i.val * (z i).val)) (by ptime) (by simpa [pow_succ] using small.mul (.const 2))
    (fun _ => ⟨c + 1, fun a => ?_⟩) ?_
    ((adder.mono c fun p => by simpa using (facts p.1).2.2).comp (fun p => y p.1) (by ptime)
      (leaves.pull (e' := ext (ext e fun a => Fin (h a + 1) × Fin 6) fun p => Str (h p.1) × Fin (h p.1 + 1) × Fin 6)
        (fun p => ⟨p.1.1, p.2⟩) (by ptree)))) fun a x => by rw [← sum, Digits.value, sum_range]
  · have := (facts a).2.2
    rw [Fintype.card_fin, add_one_mul c]
    omega
  · have : PBound (ext e fun a => Fin (h a + 1)) fun p => 4 ^ p.2.val :=
      ((small.pull Sigma.fst ptree_ext).two_pow_of_le_mul (m := fun p => 2 * p.2.val) 2 fun p => by omega).of_le
        fun p => (pow_mul 2 2 _).ge
    ptime

/-- **Counting.** -/
theorem count (hB : B ≠ .ac) (hκ : Listed e κ) (few : B.CanRead κ d)
    (htest : PDec (ext e fun _ => ℕ) fun p => test p.1 p.2)
    (h : Shallow (ext e κ) B (fun p => w p.1) (fun p => v p.1 p.2) fun p => d p.1) :
    Shallow e B w (fun a x => test a #{k | v a k x}) d := by
  cases B with
  | nc => exact (count_nc (v := v) hκ few htest).comp (fun _ x => x) hκ h
  | ac => exact (hB rfl).elim
  | tc => exact (count_tc (v := v) hκ htest).comp (fun _ x => x) hκ h

/-- The XOR of many bits. -/
theorem parity {b : ∀ a, κ a → X a → F2} (hB : B ≠ .ac) (hκ : Listed e κ) (few : B.CanRead κ d)
    (h : Shallow (ext e κ) B (fun p => w p.1) (fun p x => b p.1 p.2 x = 1) fun p => d p.1) :
    Shallow e B w (fun a x => ∑ k, b a k x = 1) d := by
  refine (count (v := fun a k x => b a k x = 1) (test := fun _ n => (n : F2) = 1) hB hκ few (by ptime) h).congr
    fun a x => ?_
  rw [F2.sum_eq_card]

/-- An inner product modulo 2. -/
theorem dotProduct {y z : ∀ a, X a → κ a → F2} (hB : B ≠ .ac) (hκ : Listed e κ) (few : B.CanRead κ d)
    (hy : Shallow (ext e κ) B (fun p => w p.1) (fun p x => y p.1 x p.2 = 1) fun p => d p.1)
    (hz : Shallow (ext e κ) B (fun p => w p.1) (fun p x => z p.1 x p.2 = 1) fun p => d p.1) :
    Shallow e B w (fun a x => y a x ⬝ᵥ z a x = 1) d :=
  parity (b := fun a k x => y a x k * z a x k) hB hκ few <| (hy.and hz).congr fun _ _ => mul_eq_one

/-- Any easy test of a sum modulo a small number, in which each term depends on one bit. A term of size `n` is counted as
`n` wires. -/
theorem sum_mod {m : α → ℕ} [∀ a, NeZero (m a)] {b : ∀ a, κ a → X a → F2} (term : ∀ a, κ a → F2 → ZMod (m a))
    (test : ∀ a, ZMod (m a) → Prop) (hκ : Listed e κ) (hm : PTime e m)
    (hterm : PTime (ext e fun a => κ a × F2) fun p => term p.1 p.2.1 p.2.2)
    (htest : PDec (ext e fun a => ZMod (m a)) fun p => test p.1 p.2)
    (h : Shallow (ext e κ) .tc (fun p => w p.1) (fun p x => b p.1 p.2 x = 1) fun p => d p.1) :
    Shallow e .tc w (fun a x => test a (∑ k, term a k (b a k x))) d := by
  refine (count (B := .tc) (w := w) (κ := fun a => Σ q : κ a × F2, Fin (term a q.1 q.2).val)
    (v := fun a u x => b a u.1.1 x = u.1.2) (test := fun a n => test a n) (by decide) (by ptime) .wide (by ptime)
    ?_).congr fun a x => ?_
  · exact eq_bit (by ptime) h⟪fun p => ⟨p.1, p.2.1.1⟩⟫
  · rw [card_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
    simp [apply_ite card]

end Shallow
end WeightedVote
