import Mathlib
import LedgerSpec.Primitives
/-! BitVec 64 with xor and gmul 0x1b is a field. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option linter.deprecated false
set_option linter.style.haveILetI false
namespace PrimeDesign.F64
abbrev V := BitVec 64
def mul : V → V → V := gmul 0x1b
abbrev F2 := ZMod 2
def mulX (r : V) : V := r <<< 1 ^^^ if r.msb then 0x1b else 0
theorem bit_mulX (a : V) {i} (h : i < 64) : (mulX a).getLsbD i = ((decide (0 < i) && a.getLsbD (i - 1)) ^^ (a.getLsbD 63 && Nat.testBit 0x1b i)) := by
  rw [mulX, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last]
  congr 1
  · cases i <;> simp [h]
  · show _ = (a.getLsbD (64 - 1) && _)
    cases a.getLsbD (64 - 1)
    · simp
    · simp only [if_true, Bool.true_and]; rfl
section ev
variable {R : Type} [CommRing R] [CharP R 2] (α : R)
def ev (a : V) : R := ∑ i ∈ range 64, if a.getLsbD i then α ^ i else 0
theorem ite_xor (x y : Bool) (c : R) : (if (x ^^ y) then c else 0) = (if x then c else 0) + if y then c else 0 := by
  cases x <;> cases y <;> simp [CharTwo.add_self_eq_zero]
theorem ev_add (a b : V) : ev α (a ^^^ b) = ev α a + ev α b := by simp only [ev, BitVec.getLsbD_xor, ite_xor, sum_add_distrib]
omit [CharP R 2] in
theorem ev_zero : ev α 0 = 0 := by simp [ev]
omit [CharP R 2] in
theorem ev_one : ev α 1 = 1 := by
  rw [ev, sum_range_succ']; simp [BitVec.getLsbD_one]
variable {α} (hα : α ^ 64 = α ^ 4 + α ^ 3 + α + 1)
include hα
theorem ev_mulX (a : V) : ev α (mulX a) = α * ev α a := by
  rw [ev, sum_congr rfl fun i m => by rw [bit_mulX a (mem_range.mp m), ite_xor], sum_add_distrib, sum_range_succ', ev,
    sum_range_succ (fun i => if a.getLsbD i then α ^ i else 0) 63, mul_add, mul_sum]
  congr 1
  · simp [pow_succ']
  · cases a.getLsbD 63
    · simp
    · rw [if_pos rfl, ← pow_succ', hα, ← sum_subset (s₁ := range 8) (by simp) fun i _ m => if_neg (by
        rw [Nat.testBit_lt_two_pow ((by decide : 0x1b < 2 ^ 8).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using m)))]; simp)]
      simp +decide [sum_range_succ]; ring
theorem ev_mul (a b : V) : ev α (mul a b) = ev α a * ev α b := by
  have : ∀ n s, ev α ((List.range' s n).foldr (fun i r => mulX r ^^^ if b.getLsbD i then a else 0) 0) =
      ev α a * ∑ i ∈ range n, if b.getLsbD (s + i) then α ^ i else 0 := fun n => by
    induction n with
    | zero => intro s; rw [List.range'_zero, List.foldr_nil, ev_zero, range_zero, sum_empty, mul_zero]
    | succ n ih =>
      intro s
      rw [List.range'_succ, List.foldr_cons, ev_add, ev_mulX hα, ih, sum_range_succ', mul_add, mul_left_comm, mul_sum]
      congr 1
      · congr 1; exact sum_congr rfl fun i _ => by rw [show s + 1 + i = s + (i + 1) by omega]; split <;> simp [pow_succ']
      · rw [Nat.add_zero]; split
        · rw [pow_zero, mul_one]
        · rw [ev_zero, mul_zero]
  have := this 64 0
  simp only [← List.range_eq_range', Nat.zero_add] at this
  exact this
end ev
noncomputable def fpol : F2[X] := X ^ 64 + (X ^ 4 + X ^ 3 + X + 1)
theorem fpol_monic : fpol.Monic ∧ fpol.natDegree = 64 := by unfold fpol; constructor; monicity!; compute_degree!
instance : CharP (AdjoinRoot fpol) 2 :=
  haveI := AdjoinRoot.nontrivial fpol (by rw [degree_eq_natDegree fpol_monic.1.ne_zero, fpol_monic.2]; decide)
  charP_of_injective_algebraMap (algebraMap F2 _).injective 2
theorem root_eq : AdjoinRoot.root fpol ^ 64 = .root fpol ^ 4 + .root fpol ^ 3 + .root fpol + 1 := by
  have := AdjoinRoot.eval₂_root fpol
  generalize AdjoinRoot.root fpol = α at *
  generalize AdjoinRoot.of fpol = g at *
  have e : eval₂ g α fpol = α ^ 64 + (α ^ 4 + α ^ 3 + α + 1) := by
    rw [show eval₂ g α fpol = eval₂ g α (X ^ 64 + (X ^ 4 + X ^ 3 + X + 1)) from rfl]
    simp only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]
  exact CharTwo.add_eq_zero.mp (e ▸ this)
theorem ev_inj' {R : Type} [CommRing R] [CharP R 2] [Algebra F2 R] (P : PowerBasis F2 R) (d : P.dim = 64) :
    Function.Injective (ev P.gen) := fun a b e => by
  have z : ev P.gen (a ^^^ b) = 0 := by rw [ev_add, e, CharTwo.add_self_eq_zero]
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  have := Fintype.linearIndependent_iff.mp P.basis.linearIndependent (fun j => if (a ^^^ b).getLsbD j then 1 else 0) (by
    rw [ev, show range 64 = range P.dim by rw [d], sum_range] at z
    simpa only [PowerBasis.coe_basis, ite_smul, one_smul, zero_smul] using z) ⟨i, d ▸ h⟩
  simp only [BitVec.getLsbD_xor] at this
  revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
theorem ev_inj : Function.Injective (ev (AdjoinRoot.root fpol)) := ev_inj' (AdjoinRoot.powerBasis' fpol_monic.1) fpol_monic.2
/-- V with xor and mul. -/
@[ext] structure G where w : V deriving DecidableEq
instance : Add G := ⟨fun a b => ⟨a.w ^^^ b.w⟩⟩
instance : Mul G := ⟨fun a b => ⟨mul a.w b.w⟩⟩
instance : Zero G := ⟨⟨0⟩⟩
instance : One G := ⟨⟨1⟩⟩
instance : Neg G := ⟨id⟩
theorem G.add_w (a b : G) : (a + b).w = a.w ^^^ b.w := rfl
theorem G.mul_w (a b : G) : (a * b).w = mul a.w b.w := rfl
theorem G.zero_w : (0 : G).w = 0 := rfl
theorem G.one_w : (1 : G).w = 1 := rfl
instance ring : CommRing G := CommRing.ofMinimalAxioms (fun _ _ _ => G.ext (ev_inj (by simp only [G.add_w, ev_add, add_assoc])))
  (fun _ => G.ext (ev_inj (by rw [G.add_w, G.zero_w, ev_add, ev_zero, zero_add])))
  (fun a => G.ext (ev_inj (by rw [G.add_w, G.zero_w, ev_add, ev_zero]; exact CharTwo.add_self_eq_zero _)))
  (fun _ _ _ => G.ext (ev_inj (by simp only [G.mul_w, ev_mul root_eq, mul_assoc]))) (fun _ _ => G.ext (ev_inj (by simp only [G.mul_w, ev_mul root_eq, mul_comm])))
  (fun _ => G.ext (ev_inj (by rw [G.mul_w, G.one_w, ev_mul root_eq, ev_one, one_mul])))
  fun _ _ _ => G.ext (ev_inj (by simp only [G.mul_w, G.add_w, ev_mul root_eq, ev_add, mul_add]))
def finEquiv : G ≃ Fin (2 ^ 64) := ⟨fun a => a.w.toFin, fun n => ⟨.ofFin n⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite G := .of_equiv _ finEquiv.symm
noncomputable instance : Fintype G := .ofFinite G
theorem card : Fintype.card G = 2 ^ 64 := (Fintype.card_congr finEquiv).trans (Fintype.card_fin _)
def xN (a : ℕ) : ℕ := (a <<< 1) % 2 ^ 64 ^^^ (a >>> 63) % 2 * 0x1b
def mulN (a b : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i r => xN r ^^^ (b >>> (63 - i)) % 2 * a) 64
theorem ite_bit (b i a : ℕ) : (b >>> i) % 2 * a = if b.testBit i then a else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with e | e <;> simp [e]
theorem toNat_mulX (a : V) : (mulX a).toNat = xN a.toNat := by
  rw [mulX, xN, BitVec.toNat_xor, BitVec.toNat_shiftLeft, ite_bit, BitVec.msb_eq_getLsbD_last]
  congr 1
  show _ = if a.getLsbD (64 - 1) then _ else _
  cases a.getLsbD (64 - 1) <;> rfl
theorem toNat_mul (a b : V) : (mul a b).toNat = mulN a.toNat b.toNat := by
  have : ∀ n ≤ 64, ((List.range' (64 - n) n).foldr (fun i r => mulX r ^^^ if b.getLsbD i then a else 0) 0).toNat =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i r => xN r ^^^ (b.toNat >>> (63 - i)) % 2 * a.toNat) n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [List.range'_succ, List.foldr_cons, BitVec.toNat_xor, toNat_mulX, show 64 - (n + 1) + 1 = 64 - n by omega, ih (by omega)]
      show _ = _ ^^^ _
      rw [ite_bit, show 64 - (n + 1) = 63 - n by omega]
      congr 1
      show _ = if b.getLsbD (63 - n) then _ else _
      cases b.getLsbD (63 - n) <;> rfl
  have := this 64 le_rfl
  rw [Nat.sub_self, ← List.range_eq_range'] at this
  exact this
def frob (a n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) a (fun _ r => mulN r r) n
theorem w_pow2 (a : G) (n) : (a ^ 2 ^ n).w.toNat = frob a.w.toNat n := by
  induction n with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ n ih => rw [pow_succ, pow_mul, pow_two, G.mul_w, toNat_mul, ih]; rfl
theorem two : (1 + 1 : G) = 0 := by decide
theorem dom : IsField G := by
  haveI : Nontrivial G := ⟨0, 1, by decide⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal G
  letI := Ideal.Quotient.field m
  letI := Fintype.ofFinite (G ⧸ m)
  haveI : CharP (G ⧸ m) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    rw [← one_add_one_eq_two, ← map_one (Ideal.Quotient.mk m), ← map_add, two, map_zero])
  obtain ⟨d, -, hd⟩ := FiniteField.card (G ⧸ m) 2
  have p : ∀ n (y : G ⧸ m), Function.IsPeriodicPt (· ^ 2) n y ↔ y ^ 2 ^ n = y := fun n y => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
  have e1 : (⟨2⟩ : G) ^ 2 ^ 64 = ⟨2⟩ := G.ext (BitVec.eq_of_toNat_eq ((w_pow2 _ _).trans (by decide +kernel)))
  have e2 : ((⟨2⟩ : G) ^ 2 ^ 32 + ⟨2⟩) * ⟨6037868468195985863⟩ = 1 := G.ext (BitVec.eq_of_toNat_eq (by rw [G.mul_w, toNat_mul, G.add_w, BitVec.toNat_xor, w_pow2]; decide +kernel))
  have big : 64 ≤ (d : ℕ) := not_lt.mp fun l => by
    have a := ((p d _).mpr (hd ▸ FiniteField.pow_card (Ideal.Quotient.mk m ⟨2⟩))).gcd ((p 64 _).mpr (by rw [← map_pow, e1]))
    have o : (d : ℕ).gcd 64 ∣ 32 := by have := d.pos; revert this l; generalize (d : ℕ) = n; intro l g; interval_cases n <;> decide
    have c := congrArg (Ideal.Quotient.mk m) e2
    rw [map_mul, map_add, map_pow, (p 32 _).mp (a.trans_dvd o), CharTwo.add_self_eq_zero, zero_mul, map_one] at c
    exact zero_ne_one c
  have bij := (Fintype.bijective_iff_surjective_and_card (Ideal.Quotient.mk m)).mpr ⟨Ideal.Quotient.mk_surjective, le_antisymm
    (by rw [card, hd]; exact Nat.pow_le_pow_right (by decide) big) (Fintype.card_le_of_surjective _ Ideal.Quotient.mk_surjective)⟩
  exact (RingEquiv.ofBijective _ bij).toMulEquiv.isField (Field.toIsField _)
noncomputable instance : Field G := dom.toField
instance : CharP G 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← one_add_one_eq_two]; exact two)
end PrimeDesign.F64
