import QuantumSponge.Circuit.Gates

/-! # The compression operators as circuits

A register that is empty or holds one of `n` contents is a flag and a number below `n`. To compress it: if the flag is set, undo the
preparation of the uniform superposition; negate the flag if the number is zero; and prepare again. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Complexity Finset

/-- A flag and a number. -/
abbrev Slot (w : ℕ) : Type := Bool × Word w

def filled (w n : ℕ) : Finset (Slot w) := (below w n).image (Prod.mk true)

theorem mem_filled {w n : ℕ} {x : Slot w} : x ∈ filled w n ↔ x.1 = true ∧ num x.2 < n := by
  obtain ⟨_ | _, l⟩ := x <;> simp [filled, mem_below]

theorem card_filled (w n : ℕ) : #(filled w n) = #(below w n) := card_image_of_injective _ (Prod.mk_right_injective _)

/-- The compression of a slot with `n` possible contents. With none, it does nothing. -/
def compressSlot (w n : ℕ) : Op (Slot w) :=
  if n = 0 then 1 else 1 - ketbra (ket (false, 0) - uniformOver (filled w n)) (ket (false, 0) - uniformOver (filled w n))

theorem exchanges_compressSlot {w n : ℕ} (h : n ≠ 0) : Exchanges (compressSlot w n) (false, 0) (filled w n) := by
  rw [compressSlot, ite_eq_right h]
  exact exchanges_reflection (by simp [mem_filled])

/-- Negates the flag if the number is zero. -/
def toggle {w : ℕ} (n : ℕ) (x : Slot w) : Slot w := (xor x.1 (decide (n ≠ 0 ∧ x.2 = 0)), x.2)

theorem compressSlot_eq {w n : ℕ} {W : Bool → Op (Word w)} (unitary : ∀ s, IsUnitary (W s)) (off : W false = 1)
    (prepares : n ≠ 0 → W true *ᵥ ket 0 = uniformOver (below w n)) :
    controlled W * basisMap (toggle n) * (controlled W)ᴴ = compressSlot w n := by
  have whole := (isIsometry_controlled unitary).mul_conjTranspose
  unfold compressSlot
  split_ifs with h
  · rw [show toggle n = (id : Slot w → Slot w) from funext fun x => by simp [toggle, h], basisMap_id, Matrix.mul_one, whole]
  have swap : basisMap (toggle (w := w) n) = 1 - ketbra (ket (false, 0) - ket (true, 0)) (ket (false, 0) - ket (true, 0)) := by
    ext ⟨s, l⟩ ⟨s', l'⟩
    by_cases zero : l' = 0
    · by_cases hl : l = 0 <;> cases s <;> cases s' <;> simp [basisMap_apply, toggle, ketbra_apply, ket_def, Matrix.one_apply, h, zero, hl]
    · simp [basisMap_apply, toggle, ketbra_apply, ket_def, Matrix.one_apply, zero]
  have image : controlled W *ᵥ (ket (false, 0) - ket (true, 0)) = ket (false, 0) - uniformOver (filled w n) := by
    have column (l) : W true l 0 = uniformOver (below w n) l := congrFun ((mulVec_ket _ _).symm.trans (prepares h)) l
    funext ⟨s, l⟩
    rw [mulVec_sub, mulVec_ket, mulVec_ket]
    cases s <;> simp [controlled_apply, off, column, uniformOver, mem_filled, card_filled, mem_below, ket_def, Matrix.one_apply]
  rw [swap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, whole, mul_ketbra, ketbra_mul, conjTranspose_conjTranspose, image]

/-- One round of amplitude amplification toward the numbers below `n`. -/
def amplify {w : ℕ} (n : ℕ) (m : Word w) (ω γ : ℂ) : Op (Word w) :=
  phaseOn univ γ * hadamardOn m * phaseOn {0} ω * hadamardOn m * phaseOn (below w n) ω * hadamardOn m

theorem exists_amplify {w n : ℕ} (le : n ≤ 2 ^ w) : ∃ (m : Word w) (ω γ : ℂ), ‖ω‖ = 1 ∧ ‖γ‖ = 1 ∧
    (n = 0 → amplify n m ω γ = 1) ∧ (n ≠ 0 → amplify n m ω γ *ᵥ ket 0 = uniformOver (below w n)) := by
  by_cases zero : n = 0
  · exact ⟨0, 1, 1, norm_one, norm_one, fun _ => by simp [amplify, phaseOn, hadamardOn_zero], fun h => (h zero).elim⟩
  have short : Nat.clog 2 n ≤ w := Nat.clog_le_of_le_pow le
  have near : 2 ^ Nat.clog 2 n ≤ 4 * n := by
    rcases h : Nat.clog 2 n with _ | k
    · omega
    · have := mt (Nat.clog_le_of_le_pow (b := 2) (x := n) (y := k)) (by omega)
      rw [Nat.pow_succ]; omega
  obtain ⟨ω, γ, hω, hγ, prepares⟩ := exists_amplification (s := below w n) (isReflection_hadamardOn _) (hadamardOn_mulVec_zero short)
    (fun l h => mem_below.2 ((mem_below.1 h).trans_le (Nat.le_pow_clog one_lt_two n)))
    (by rw [card_below le]; omega) (by rwa [card_below le, card_below (Nat.pow_le_pow_right (by omega) short)])
  exact ⟨_, ω, γ, hω, hγ, fun h => (zero h).elim, fun _ => prepares⟩

variable {P : Type} [Scale P] [Family] [Lengths P] {X α : P → Type} [∀ p, Bits (α p)] [Short α] {e : ∀ p, X p → α p}

/-- Compression is fast if the number of contents comes from a short list, which starts with 0. -/
theorem Local.compressSlot (size : P → ℕ → ℕ) (first : ∀ p, size p 0 = 0) (fits : ∀ p i, size p i ≤ 2 ^ width p) {j : ∀ p, X p → ℕ}
    (hj : Scalar e j) (le : ∀ p x, j p x ≤ rows p) : Local 0 e fun p _ x => compressSlot (width p) (size p (j p x)) := by
  choose m ω γ hω hγ off prepares using fun p i => exists_amplify (fits p i)
  have sizes {Y β : P → Type} [∀ p, Bits (β p)] {e : ∀ p, Y p → β p} : Held e byIndex fun p _ i => size p i :=
    (Arr.const size (Soft.refl.add (narrow_const 1)) fun p i _ => (fits p i).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))).held
  -- When the flag is not set, the first place of the list is used, and nothing happens.
  let i p (x : X p × Bool) := if x.2 = true then j p x.1 else 0
  have hi : Scalar (withRegister e fun _ => Bool) i :=
    cheap_register.test.ite (hj.via (fun p (x : X p × Bool) => x.1) cheap_context) (.numeral 0)
  have le' (p x) : i p x ≤ rows p := by have := le p x.1; simp only [i]; split_ifs <;> omega
  have word := cheap_register (e := withRegister e fun _ => Bool) (L := fun p => Word (width p))
  have H := Local.hadamardOn Soft.refl.affordable (Cheap.lookup (f := fun p _ i => m p i) (.const _) Soft.refl hi le')
  have all (ω) (h : ∀ p i, ‖ω p i‖ = 1) := Local.phaseOn (L := fun p => Word (width p)) (s := fun _ _ => univ) ω h hi le'
    ((Tested.const fun _ => True).congr fun _ _ _ => by simp)
  have zero (ω) (h : ∀ p i, ‖ω p i‖ = 1) := Local.phaseOn (L := fun p => Word (width p)) (s := fun _ _ => {0}) ω h hi le'
    ((word.testEq Soft.refl (.const fun _ => 0)).congr fun _ _ _ => mem_singleton.symm)
  have low (ω) (h : ∀ p i, ‖ω p i‖ = 1) := Local.phaseOn (L := fun p => Word (width p))
    (s := fun p x => below (width p) (size p (i p x))) ω h hi le'
    (((word.scalar Soft.refl).lt ((sizes.lookup hi le').via (fun p (x : (X p × Bool) × Word (width p)) => x.1) cheap_context)).congr
      fun _ _ _ => mem_below.symm)
  have conj {ω : P → ℕ → ℂ} (h : ∀ p i, ‖ω p i‖ = 1) (p i) : ‖star (ω p i)‖ = 1 := (norm_star _).trans (h p i)
  let W p (x : X p) (s : Bool) := amplify (size p (i p (x, s))) (m p (i p (x, s))) (ω p (i p (x, s))) (γ p (i p (x, s)))
  have prepare : Local 0 e fun p _ x => Shared.Quantum.controlled (W p x) :=
    .controlled (U := fun p _ x => W p x) ((((((all γ hγ).mul H).mul (zero ω hω)).mul H).mul (low ω hω)).mul H)
  have unprepare : Local 0 e fun p _ x => Shared.Quantum.controlled fun s => (W p x s)ᴴ :=
    .controlled (U := fun p _ x s => (W p x s)ᴴ)
      ((H.mul ((low _ (conj hω)).mul (H.mul ((zero _ (conj hω)).mul (H.mul (all _ (conj hγ))))))).congr
      fun p _ x => by simp only [W, amplify, conjTranspose_mul, conjTranspose_phaseOn, (isReflection_hadamardOn _).hermitian])
  have slot := cheap_register (e := e) (L := fun p => Slot (width p))
  have flips := (((sizes.lookup hj le).via (fun p (x : X p × Slot (width p)) => x.1) cheap_context).eq (.numeral 0)).not.and
    (slot.snd.testEq Soft.refl (.const fun _ => 0))
  have flip : Local 0 e fun p _ x => basisMap (toggle (w := width p) (size p (j p x))) :=
    .involution ((((slot.fst.pair flips.bool).map (u := fun _ y => xor y.1 y.2) (s := fun _ => 1)
      (fun _ => (IsProj.id.fst.hasCirc (s := 0)).boolOp xor (IsProj.id.snd.hasCirc (s := 0))) (narrow_const 1).affordable)).pair slot.snd)
      fun _ _ l => Prod.ext (Bool.bne_self_right l.1 _) rfl
  refine ((prepare.mul flip).mul unprepare).congr fun p _ x => ?_
  rw [← conjTranspose_controlled]
  refine compressSlot_eq (fun s => ?_) (off p 0 (first p)) (prepares p (j p x))
  have H := (isReflection_hadamardOn (m p (i p (x, s)))).isUnitary
  exact (((((isUnitary_phaseOn _ (hγ _ _)).mul H).mul (isUnitary_phaseOn _ (hω _ _))).mul H).mul (isUnitary_phaseOn _ (hω _ _))).mul H

end QuantumSponge.Circuit
