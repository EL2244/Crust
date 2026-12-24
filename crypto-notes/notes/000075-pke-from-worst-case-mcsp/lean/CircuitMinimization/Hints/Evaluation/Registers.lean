import Mathlib
import Foundations.Bits.Field
import Foundations.Math.MvPolyFun
import Foundations.Program.Fold

/-! # Computing in a register that is already full

This is the method of Cook and Mertz. Suppose that we can add a vector u of bits to a register, whatever it holds. Let Φ be the multilinear
extension of a function F to a large enough field of characteristic two. For every τ, the sum of Φ(θτ + u) over all θ ≠ 0 is F(u). So we can
add F(u) to one register by borrowing the other, which holds τ, and returning it as it was. Two registers serve a recursion of any depth. -/

noncomputable section
namespace CircuitMinimization.Evaluation
open Pke Finset Classical

section Machines
variable {α Q : Type} [Bits α] {T : ℕ}

/-- The change of state τ, which depends on the input, is a sequence of ℓ steps that each have branching programs of size T. -/
inductive Runs (T : ℕ) : (α → Q → Q) → ℕ → Prop
  | idle : Runs T (fun _ q => q) 0
  | next {τ step : α → Q → Q} {ℓ : ℕ} : Runs T τ ℓ → (∀ q, HasStateProg (step · q) T) → Runs T (fun x q => step x (τ x q)) (ℓ + 1)

variable {τ τ' : α → Q → Q} {ℓ ℓ' : ℕ}

theorem Runs.andThen (h : Runs T τ ℓ) (h' : Runs T τ' ℓ') : Runs T (fun x q => τ' x (τ x q)) (ℓ + ℓ') := by
  induction h' with
  | idle => exact h
  | next _ cheap ih => exact ih.next cheap

/-- A step that does not read the input. -/
theorem Runs.blind (pos : 1 ≤ T) (h : Runs T τ ℓ) (step : Q → Q) : Runs T (fun x q => step (τ x q)) (ℓ + 1) :=
  h.next (step := fun _ => step) fun _ _ => (IsAffine.const _).hasProg.mono pos

theorem Runs.of_le (pos : 1 ≤ T) (h : Runs T τ ℓ) (le : ℓ ≤ ℓ') (same : ∀ x q, τ x q = τ' x q) : Runs T τ' ℓ' := by
  obtain rfl : τ = τ' := funext fun x => funext (same x)
  induction le with
  | refl => exact h
  | step _ ih => exact ih.blind pos id

/-- The configurations of the machine are the nodes of a branching program. -/
theorem Runs.hasProg [Fintype Q] (h : Runs T τ ℓ) (start : Q) (accept : Q → F2) :
    HasProg (fun x => accept (τ x start)) (ℓ * Fintype.card Q * (Fintype.card Q * T + 1) + 1) := by
  suffices ∃ (state : ℕ → α → Q) (step : ℕ → Q → α → Q), (∀ x, state 0 x = start) ∧ (∀ x, state ℓ x = τ x start) ∧
      ∀ i < ℓ, (∀ q, HasStateProg (step i q) T) ∧ ∀ x, state (i + 1) x = step i (state i x) x by
    obtain ⟨state, step, first, last, steps⟩ := this
    exact (HasProg.fold first (fun i lt => (steps i lt).1) (fun i lt => (steps i lt).2) accept).congr fun x => by rw [last]
  induction h with
  | idle => exact ⟨fun _ _ => start, fun _ q _ => q, fun _ => rfl, fun _ => rfl, nofun⟩
  | @next τ new ℓ _ cheap ih =>
    obtain ⟨state, step, first, last, steps⟩ := ih
    refine ⟨fun i => if i ≤ ℓ then state i else fun x => new x (τ x start), fun i => if i < ℓ then step i else fun q x => new x q,
      by simpa using first, by simp, fun i lt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with early | rfl
    · simpa only [ite_eq_left early, ite_eq_left early.le, ite_eq_left (show i + 1 ≤ ℓ from early)] using steps i early
    · simpa [last] using cheap

end Machines

variable {h : ℕ} {K : BinField h} {ι : Type} [Fintype ι]

variable (K) in
/-- A vector of bits as a vector over the field. -/
def lift (u : ι → F2) : ι → K := fun i => ZMod.castHom dvd_rfl K (u i)

theorem lift_add (u v : ι → F2) : lift K (u + v) = lift K u + lift K v := funext fun _ => map_add ..

/-- The multilinear extension of F. -/
def extension (F : (ι → F2) → ι → K) (y : ι → K) : ι → K := fun i => ∑ u, F u i * ∏ j, (y j + (lift K u j + 1))

theorem extension_lift (F : (ι → F2) → ι → K) (u : ι → F2) : extension F (lift K u) = F u := funext fun i => by
  refine (sum_eq_single_of_mem u (mem_univ _) fun v _ other => ?_).trans (by simp [LinearBits.add_add_cancel_left])
  obtain ⟨j, differ⟩ := Function.ne_iff.1 other
  have : lift K u j + lift K v j = 1 := by
    rw [lift, lift, ← map_add, F2.add_eq_one_iff.2 differ.symm, map_one]
  rw [prod_eq_zero (mem_univ j) (by rw [← add_assoc, this, LinearBits.add_self]), mul_zero]

/-- A polynomial of low degree sums to zero along every line. -/
theorem sum_line {Φ : (ι → K) → K} (low : DegLT Φ (Fintype.card K - 1)) (τ v : ι → K) : ∑ θ : K, Φ (θ • τ + v) = 0 := by
  refine low.induction (p := fun Φ => ∑ θ : K, Φ (θ • τ + v) = 0) (fun e small i => ?_) (by simp)
    (fun f g hf hg => by rw [sum_add_distrib, hf, hg, add_zero]) fun c f hf => by rw [← mul_sum, hf, mul_zero]
  simpa using sum_weights_prod (κ := fun _ : K => 1) (c := fun _ => 0)
    (fun j le => by simpa using FiniteField.sum_pow_lt_card_sub_one K j (le.trans_lt small)) i τ v

theorem sum_extension (large : Fintype.card ι + 2 ≤ 2 ^ h) (F : (ι → F2) → ι → K) (τ : ι → K) (u : ι → F2) :
    ∑ θ ∈ univ.erase (0 : K), extension F (θ • τ + lift K u) = F u := by
  have whole : ∑ θ : K, extension F (θ • τ + lift K u) = 0 := funext fun i => by
    rw [Finset.sum_apply]
    exact sum_line (Φ := fun y => extension F y i) (.sum _ fun v _ => .const_mul _
      (.prod_of_card_lt (by rw [card_univ, K.card]; omega) fun j => (DegLT.var j).add (.const _))) τ _
  rw [← sum_erase_add _ _ (mem_univ 0), zero_smul, zero_add, extension_lift] at whole
  exact LinearBits.add_eq_zero.1 whole

variable {α : Type} [Bits α] {T ℓ ℓ' : ℕ} {u v : α → ι → F2}

variable (K) in
/-- In ℓ steps, a machine with two registers adds the bits u to the first and restores the second. -/
def Adds (T : ℕ) (u : α → ι → F2) (ℓ : ℕ) : Prop := Runs T (fun x (q : (ι → K) × (ι → K)) => (q.1 + lift K (u x), q.2)) ℓ

theorem Adds.add (pos : 1 ≤ T) (hu : Adds K T u ℓ) (hv : Adds K T v ℓ') : Adds K T (fun x => u x + v x) (ℓ + ℓ') :=
  (Runs.andThen hu hv).of_le pos le_rfl fun x q => by simp only [lift_add, add_assoc]

/-- **The step of Cook and Mertz.** If we can add u, then we can add F(u), where one step of the machine can read F off the input. -/
theorem Adds.apply (pos : 1 ≤ T) (large : Fintype.card ι + 2 ≤ 2 ^ h) (hu : Adds K T u ℓ) {F : α → (ι → F2) → ι → F2}
    (readable : ∀ test : ((ι → F2) → ι → F2) → F2, HasProg (fun x => test (F x)) T) :
    Adds K T (fun x => F x (u x)) (2 ^ h * (2 * ℓ + 3) + 2) := by
  let Φ (x : α) := extension fun v => lift K (F x v)
  -- Multiply the first register by θ, add u, add Φ of the result to the second register, and undo the first two operations.
  have term (θ : K) (unit : θ ≠ 0) :
      Runs T (fun x (q : (ι → K) × (ι → K)) => (q.1, q.2 + Φ x (θ • q.1 + lift K (u x)))) (2 * ℓ + 3) := by
    have there := (Runs.idle.blind pos fun q : (ι → K) × (ι → K) => (θ • q.1, q.2)).andThen hu
    have added := there.next (step := fun x q => (q.1, q.2 + Φ x q.1)) fun q q' =>
      (readable fun G => if (q.1, q.2 + extension (fun v => lift K (G v)) q.1) = q' then 1 else 0).congr fun x => by congr
    exact ((added.andThen hu).blind pos fun q => (θ⁻¹ • q.1, q.2)).of_le pos (by omega) fun x q => by
      simp only [LinearBits.add_add_cancel_right, smul_smul, inv_mul_cancel₀ unit, one_smul]
  have terms (Θ : Finset K) : 0 ∉ Θ →
      Runs T (fun x (q : (ι → K) × (ι → K)) => (q.1, q.2 + ∑ θ ∈ Θ, Φ x (θ • q.1 + lift K (u x)))) (#Θ * (2 * ℓ + 3)) := by
    induction Θ using Finset.induction_on with
    | empty => exact fun _ => Runs.idle.of_le pos (Nat.zero_le _) (by simp)
    | insert θ Θ new ih =>
      intro units
      rw [mem_insert, not_or] at units
      exact ((term θ (Ne.symm units.1)).andThen (ih units.2)).of_le pos (by rw [card_insert_of_notMem new]; linarith)
        fun x q => by simp only [sum_insert new, add_assoc]
  have count : #(univ.erase (0 : K)) ≤ 2 ^ h := (card_le_univ _).trans_eq K.card
  refine (((Runs.idle.blind pos Prod.swap).andThen (terms (univ.erase 0) (by simp))).blind pos Prod.swap).of_le pos
    (by have := Nat.mul_le_mul_right (2 * ℓ + 3) count; omega) fun x q => ?_
  simp only [Φ, sum_extension large, Prod.swap]

end CircuitMinimization.Evaluation
