import QuantumIdealCipher.Gates.Steps
import QuantumIdealCipher.Background.EvenStates
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.Bits.Binary
import Shared.LinearAlgebra.Estimates

/-! # Rolling dice with Hadamard gates

A uniform superposition of three values cannot be prepared exactly with our gates. So a die with `k` faces is rolled by
dividing a long random number by `k`. The remainder is the outcome. The rest of the number is junk that is kept, and
that is almost independent of the outcome. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity Finset
open scoped Kronecker

section Roll
variable {ι : Type} (top : ι → ℕ) {B : ℕ}

/-- Die `i` has the faces `0, …, top i`. -/
abbrev Dice : Type := ∀ i, Fin (top i + 1)

/-- Splits each number of `B` bits into its remainder and a multiple of the number of faces. -/
def roll (x : ι → Word B) : Dice top × (ι → Word B) :=
  (fun i => ⟨num (x i) % (top i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    fun i => bin B (num (x i) - num (x i) % (top i + 1)))

/-- Adds the two parts together again. -/
def unroll (p : Dice top × (ι → Word B)) : ι → Word B := fun i => bin B (num (p.2 i) + (p.1 i).val)

theorem unroll_roll (x : ι → Word B) : unroll top (roll top x) = x := by
  funext i
  simp only [unroll, roll]
  rw [num_bin ((Nat.sub_le _ _).trans_lt (num_lt _)), Nat.sub_add_cancel (Nat.mod_le _ _), bin_num]

theorem roll_injective : Function.Injective (roll top (B := B)) := Function.LeftInverse.injective (unroll_roll top)

/-- Unless a number is close to `2 ^ B`, its junk goes with every outcome. -/
theorem roll_unroll {x : ι → Word B} (low : ∀ i, num (x i) + top i < 2 ^ B) (ω : Dice top) :
    roll top (unroll top (ω, (roll top x).2)) = (ω, (roll top x).2) := by
  have multiple (i) : num (x i) - num (x i) % (top i + 1) = (top i + 1) * (num (x i) / (top i + 1)) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod ..).symm
  have value (i) : num (unroll top (ω, (roll top x).2) i) = (top i + 1) * (num (x i) / (top i + 1)) + ω i := by
    specialize low i
    simp only [unroll, roll]
    rw [num_bin (n := num (x i) - _) (by omega), num_bin (by omega), multiple]
  have remainder (i) : num (unroll top (ω, (roll top x).2) i) % (top i + 1) = ω i := by
    rw [value, Nat.mul_add_mod, Nat.mod_eq_of_lt (ω i).2]
  refine Prod.ext (funext fun i => Fin.ext (remainder i)) (funext fun i => congrArg (bin B) ?_)
  change num (unroll top _ i) - num (unroll top _ i) % (top i + 1) = num (x i) - num (x i) % (top i + 1)
  rw [remainder, value, multiple, Nat.add_sub_cancel]

variable [Fintype ι] [DecidableEq ι]

variable (B) in
/-- The tuples in which no number is close to `2 ^ B`. -/
def lowNumbers : Finset (ι → Word B) := Fintype.piFinset fun i => (range (2 ^ B - top i)).image (bin B)

theorem lt_of_mem_lowNumbers {x : ι → Word B} (h : x ∈ lowNumbers top B) (i : ι) : num (x i) + top i < 2 ^ B := by
  obtain ⟨v, low, same⟩ := mem_image.1 (Fintype.mem_piFinset.1 h i)
  rw [mem_range] at low
  rw [← same, num_bin (by omega)]
  omega

/-- These are most of the tuples. -/
theorem le_card_lowNumbers (small : ∀ i, top i ≤ 2 ^ B) :
    1 - (∑ i, top i : ℕ) / 2 ^ B ≤ (#(lowNumbers top B) / Fintype.card (ι → Word B) : ℝ) := by
  have each (i) : #((range (2 ^ B - top i)).image (bin B)) = 2 ^ B - top i := by
    refine (card_image_of_injOn fun u hu v hv => bin_injOn ?_ ?_).trans (card_range _)
    exacts [(mem_range.1 hu).trans_le (Nat.sub_le ..), (mem_range.1 hv).trans_le (Nat.sub_le ..)]
  calc (1 - (∑ i, top i : ℕ) / 2 ^ B : ℝ)
    _ = 1 - ∑ i, (top i / 2 ^ B : ℝ) := by rw [Nat.cast_sum, sum_div]
    _ ≤ ∏ i, (1 - top i / 2 ^ B : ℝ) := Real.one_sub_sum_le_prod_one_sub _ (fun _ _ => by positivity)
        fun i _ => (div_le_one (by positivity)).2 (by exact_mod_cast small i)
    _ = #(lowNumbers top B) / Fintype.card (ι → Word B) := by
      rw [lowNumbers, Fintype.card_pi, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
      exact prod_congr rfl fun i _ => by simp [each, Nat.cast_sub (small i), sub_div]

/-- **With long enough numbers, the dice are almost uniform and almost independent of the junk.** -/
theorem exists_junk_close {k : ℕ} (long : B = ∑ i, top i + 2 * k + 1) : ∃ χ : Ket (ι → Word B), IsState χ ∧
    ‖basisMap (roll top) *ᵥ uniformKet _ - tensor (uniformKet (Dice top)) χ‖₂ ≤ 1 / 2 ^ k := by
  -- The state is uniform over all rolls. We compare it with the rolls whose junk goes with every outcome.
  let junk := (lowNumbers top B).image fun x => (roll top x).2
  let fair := (univ : Finset (Dice top)) ×ˢ junk
  let all := univ.image (roll top (B := B))
  have sub : fair ⊆ all := by
    rintro ⟨ω, j⟩ h
    obtain ⟨x, low, rfl⟩ := mem_image.1 (mem_product.1 h).2
    exact mem_image.2 ⟨_, mem_univ _, roll_unroll top (lt_of_mem_lowNumbers top low) ω⟩
  have total : ∑ i, top i ≤ 2 ^ ∑ i, top i := Nat.lt_two_pow_self.le
  have small (i) : top i ≤ 2 ^ B := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (total.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have many : #(lowNumbers top B) ≤ #fair := card_le_card_of_injOn (roll top)
    (fun x low => mem_product.2 ⟨mem_univ _, mem_image_of_mem _ low⟩) (roll_injective top).injOn
  have most : 1 - (1 / 2 ^ k) ^ 2 / 2 ≤ (#fair / #all : ℝ) := calc
    _ = 1 - (2 ^ ∑ i, top i : ℝ) / 2 ^ B := by
      rw [long, pow_succ _ (_ + _), pow_add, mul_comm 2 k, pow_mul]
      field_simp
    _ ≤ 1 - ((∑ i, top i : ℕ) : ℝ) / 2 ^ B := by
      gcongr
      exact_mod_cast total
    _ ≤ #(lowNumbers top B) / Fintype.card (ι → Word B) := le_card_lowNumbers top small
    _ ≤ #fair / #all := by
      rw [card_image_of_injective univ (roll_injective top), card_univ]
      gcongr
  have nonempty : fair.Nonempty := nonempty_iff_ne_empty.2 fun empty => by
    have : (1 / 2 ^ k : ℝ) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))
    rw [empty, card_empty, Nat.cast_zero, zero_div] at most
    linarith
  have rolled : basisMap (roll top) *ᵥ uniformKet _ = evenOver (· ∈ all) := by
    simp only [← evenOver_range (roll_injective top), all, mem_image, mem_univ, true_and]
  have independent : tensor (uniformKet (Dice top)) (evenOver (· ∈ junk)) = evenOver (· ∈ fair) := by
    rw [← evenOver_true]
    exact funext (evenOver_mul (.refl _) (by simp [fair]))
  refine ⟨evenOver (· ∈ junk), isState_evenOver (nonempty_product.1 nonempty).2, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [rolled, independent, norm₂_sq]
  linarith [normSq_evenOver_sub sub nonempty]

end Roll

/-- The error `1 / 2ⁿ` of the dice is smaller than the other errors. -/
theorem two_rpow_quarter_le (n : ℕ) : (2 : ℝ) ^ (n / 4 : ℝ) ≤ 2 ^ n :=
  (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_self n.cast_nonneg (by norm_num))).trans_eq
    (Real.rpow_natCast ..)

/-- Hadamard gates take zero to the uniform superposition. -/
theorem fourier_mulVec_zeros {W : Type} [Fintype W] [DecidableEq W] (n : ℕ) :
    (fourier n *ᵥ ket fun (_ : W) _ => 0) = uniformKet _ := by
  rw [← evenOver_true]
  refine eq_evenOver (c := ∏ _ : W, ∏ _ : Fin n, 1 / √2) (isUnitary_fourier.isState_mulVec (isState_ket _)) (by simp) ?_
  funext z
  simp [mulVec_ket, fourier, tensorPi_apply, keep_apply]

/-! ## States that can be prepared -/

variable {α : Type} {e : α → Complexity.Tree} {F Z Z' ι : α → Type} {O : ∀ a, F a → QGate} {k B : α → ℕ}

/-- An efficient circuit prepares a state `φ` that is within `2⁻ᵏ` of `ψ`, beside some junk `χ`. -/
def Prepared [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] (e : α → Complexity.Tree) (O : ∀ a, F a → QGate)
    (ψ : ∀ a, Ket (Z a)) (k : α → ℕ) : Prop :=
  ∃ (J : α → Type) (_ : ∀ a, Coded (J a)) (_ : ∀ a, Fintype (J a)) (_ : ∀ a, DecidableEq (J a))
    (φ : ∀ a, Ket (Z a × J a)), Stored e J ∧
      EfficientOp e O True (fun a _ => of fun z (_ : Unit) => φ a z) (fun _ => 0) ∧
      ∀ a, IsState (φ a) ∧ ∃ χ, IsState χ ∧ ‖φ a - tensor (ψ a) χ‖₂ ≤ 1 / 2 ^ k a

/-- A reversible computation may follow. -/
theorem Prepared.map [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Coded (Z' a)]
    [∀ a, Fintype (Z' a)] [∀ a, DecidableEq (Z' a)] {ψ : ∀ a, Ket (Z a)} (h : Prepared e O ψ k)
    {g : ∀ a, Z a → Z' a} (hg : PEmbedding e g) (hZ' : Stored e Z') :
    Prepared e O (fun a => basisMap (g a) *ᵥ ψ a) k := by
  obtain ⟨J, _, _, _, φ, hJ, prepares, close⟩ := h
  have maps := EfficientOp.classical (O := O) (quantum := True) (hg.beside (R := J)) prepares.output (hZ'.prod hJ)
  refine ⟨J, inferInstance, inferInstance, inferInstance, fun a => basisMap (g a) ⊗ₖ (1 : Op (J a)) *ᵥ φ a, hJ,
    (prepares.comp maps).congr (fun a _ => ?_) fun _ => rfl, fun a => ?_⟩
  · simp only [basisMap_beside]
    rfl
  obtain ⟨state, χ, hχ, near⟩ := close a
  have isometry := (isIsometry_basisMap (hg.injective a)).kronecker (isUnitary_one (ι := J a))
  rw [← isometry.norm₂_mulVec, mulVec_sub, kronecker_mulVec_tensor, one_mulVec] at near
  exact ⟨isometry.isState_mulVec state, χ, hχ, near⟩

@[ptime] theorem btime_num {x : ∀ a, Word (B a)} (hx : PTime e x) : BTime e fun a => num (x a) := by
  have := hx.listed
  unfold num
  polytime

variable [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {top : ∀ a, ι a → ℕ} (hι : Listed e ι)
  (htop : PTime (ext e ι) fun p => top p.1 p.2)
include hι htop

theorem embeds_roll (hB : PTime e B) : PEmbedding e fun a => roll (top a) (B := B a) := by
  have remainder : PTime (ext (ext e fun a => ι a → Word (B a)) fun p => ι p.1)
      fun p => num (p.1.2 p.2) % (top p.1.1 p.2 + 1) := .modBinary (by ptime) (by ptime) fun _ => Nat.succ_pos _
  refine .of_inverse (fun a => unroll (top a)) (fun _ => unroll_roll _) ?_ ?_
  · unfold roll bin binDigit
    polytime
  · unfold unroll bin binDigit
    polytime

variable [∀ a, DecidableEq (ι a)]

/-- Writes zeros, applies Hadamard gates to them, and divides. -/
theorem EfficientOp.roll (hB : PTime e B) : EfficientOp e O True
    (fun a _ => of fun z (_ : Unit) => (basisMap (roll (top a)) *ᵥ uniformKet (ι a → Word (B a))) z) fun _ => 0 := by
  have zeros := EfficientOp.classical (e := e) (O := O) (quantum := True)
    (g := fun a (_ : Unit) (_ : ι a) (_ : Fin (B a)) => (0 : F2)) (.of_inverse (fun _ _ => ()) fun _ _ => rfl)
    (.const _) (by ptime)
  have divides := EfficientOp.classical (O := O) (quantum := True) (embeds_roll hι htop hB) (by ptime) (by ptime)
  refine ((zeros.comp (.fourier hι hB)).comp divides).congr (fun a _ => Matrix.ext fun z _ => ?_) fun _ => rfl
  rw [of_apply, ← fourier_mulVec_zeros, mul_basisMap, mulVec_ket]
  rfl

/-- **Dice can be rolled in polynomial time.** -/
theorem Prepared.dice (hk : PTime e k) : Prepared e O (fun a => uniformKet (Dice (top a))) k := by
  have hB : PTime e fun a => ∑ i, top a i + 2 * k a + 1 := by ptime
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, by ptime, .roll hι htop hB, fun a => ?_⟩
  exact ⟨(isIsometry_basisMap (roll_injective _)).isState_mulVec isState_uniformKet, exists_junk_close _ rfl⟩

/-- A bit is a die with two faces. -/
def diceWithBits {ι Z : Type} {n : ℕ} {top : ι → ℕ} {top' : ι ⊕ Z × Fin n → ℕ} (dice : ∀ i, top' (.inl i) = top i)
    (bits : ∀ i, top' (.inr i) = 1) : Dice top' ≃ Dice top × (Z → Word n) where
  toFun d := (fun i => ⟨(d (.inl i)).val, dice i ▸ (d _).2⟩, fun z i => if (d (.inr (z, i))).val = 0 then 0 else 1)
  invFun p i := ⟨i.elim (fun i => (p.1 i).val) fun i => if p.2 i.1 i.2 = 0 then 0 else 1, by
    rcases i with i | i
    · exact dice i ▸ (p.1 i).2
    · rw [bits, Sum.elim_inr]
      split_ifs <;> omega⟩
  left_inv d := by
    refine funext fun i => Fin.ext ?_
    rcases i with i | i
    · rfl
    have two : (d (.inr i)).val < 1 + 1 := (d (.inr i)).2.trans_eq (congrArg _ (bits i))
    by_cases zero : (d (.inr i)).val = 0 <;> simp only [Sum.elim_inr, zero, ite_true, ite_false, one_ne_zero]
    omega
  right_inv p := Prod.ext rfl (funext₂ fun z i => by rcases F2.eq_zero_or_one (p.2 z i) with h | h <;> simp [h])

/-- Dice, together with uniform words. -/
theorem Prepared.dice_and_words [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] {n : α → ℕ}
    (hZ : Listed e Z) (hn : PTime e n) (hk : PTime e k) :
    Prepared e O (fun a => uniformKet (Dice (top a) × (Z a → Word (n a)))) k := by
  obtain ⟨top', _, dice, bits⟩ : ∃ top' : ∀ a, ι a ⊕ Z a × Fin (n a) → ℕ, PTime e top' ∧
      (∀ a i, top' a (.inl i) = top a i) ∧ ∀ a i, top' a (.inr i) = 1 :=
    ⟨fun a i => i.elim (top a) fun _ => 1, by ptime, fun _ _ => rfl, fun _ _ => rfl⟩
  have splits : PEmbedding e fun a => diceWithBits (dice a) (bits a) := by
    refine .of_inverse (fun a => (diceWithBits (dice a) (bits a)).symm) (fun a => Equiv.symm_apply_apply _) ?_ ?_
    all_goals
      dsimp only [diceWithBits, Equiv.symm, DFunLike.coe, EquivLike.coe]
      ptime
  convert (Prepared.dice (O := O) (top := top') (by ptime) (by ptime) hk).map splits (by ptime) using 1
  funext a z
  rw [basisMap_equiv_mulVec]
  exact congrArg (fun c : ℕ => (((√c)⁻¹ : ℝ) : ℂ)) (Fintype.card_congr (diceWithBits (dice a) (bits a)).symm)

end QuantumIdealCipher
