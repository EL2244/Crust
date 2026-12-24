import RefutingSat.Definitions.PartTwo
import RefutingSat.Circuits.Sampling
import Shared.Probability.Part

/-!
# Getting rid of the models

From here on, formulas are uniform, and clauses with a repeated variable are simply ignored. Hardness in this form follows
from hardness in either of the usual models: a refuter for distinct variables may overwrite a few clauses with ones that are
ignored. The cipher needs even less, since it can use a solution in `k` parts.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter

variable {k n m m' S S' : ℕ}

/-- `x` satisfies all clauses that have distinct variables. -/
def Solves (x : Fin n → F2) (Φ : Formula k n m) : Prop := ∀ i, Distinct (Φ i) → ¬Falsifies x (Φ i)

/-- A circuit of size `S` that rejects all formulas with a solution accepts less than half of all formulas. -/
def Hard (k n m S : ℕ) [NeZero n] : Prop :=
  ∀ A : Formula k n m → F2, HasCirc A S → (∀ Φ x, Solves x Φ → A Φ ≠ 1) → (unif _).pr (A · = 1) < 1 / 2

variable [NeZero n]

open Classical in
/-- Redraw a sample if it has the property `E`, on the condition that it has it again. The law stays the same. -/
theorem redraw_cond {α : Type} (μ : Law α) {E : α → Prop} (pos : 0 < μ.pr E) :
    (μ.bind fun a => (μ.cond E).map fun b => if E a then b else a) = μ := by
  refine Law.ext' fun φ => ?_
  have split (a) : ((μ.cond E).ex fun b => φ (if E a then b else a)) =
      φ a + ((if E a then 1 else 0) * (μ.cond E).ex φ - if E a then φ a else 0) := by
    by_cases h : E a <;> simp [h]
  simp only [Law.ex_bind, Law.ex_map, split, Law.ex_add, Law.ex_sub, Law.ex_mul_const, ← Law.pr_eq]
  rw [Law.ex_cond pos, mul_div_cancel₀ _ pos.ne']
  simp

/-- Hardness in either model gives hardness in this form. -/
theorem HardToRefute.hard {model : Model} (h : HardToRefute model k n m S) (wide : k ≤ n) : Hard k n m S := by
  classical
  intro A circ sound
  refine not_le.1 fun half => ?_
  rw [unif_fun] at half
  cases model with
  | uniform => exact h A circ ⟨half, fun Φ accept ⟨x, sat⟩ => sound Φ x (fun i _ => sat i) accept⟩
  | distinct =>
    have pos : 0 < (unif (Clause k n)).pr Distinct :=
      pr_unif_pos ⟨fun l => (Fin.castLE wide l, 0), Fin.castLE_injective wide⟩
    rw [← redraw_cond _ pos, Law.iid, Law.pi_bind, Law.pr_bind] at half
    obtain ⟨Ψ, best⟩ := Law.exists_ex_le (Law.pi fun _ : Fin m => unif (Clause k n)) _
    replace half := half.trans best
    rw [Law.pi_map, Law.pr_map] at half
    refine h (fun Φ => A fun i => if Distinct (Ψ i) then Φ i else Ψ i)
      (circ.comp_proj (.pi fun i => .ite _ (.apply i) (.const _))) ⟨half, fun Φ accept ⟨x, sat⟩ => ?_⟩
    refine sound _ x (fun i => ?_) accept
    by_cases hi : Distinct (Ψ i) <;> simp [hi, sat i]

/-- A circuit may ignore clauses. -/
theorem Hard.mono (h : Hard k n m S) (fewer : m' ≤ m) (smaller : S' ≤ S) : Hard k n m' S' := fun A circ sound =>
  (pr_unif_comp (law_restrict (Fin.castLE_injective fewer)) (A · = 1)).ge.trans_lt <|
    h _ ((circ.mono smaller).comp_proj (.pi fun _ => .apply _)) fun _ x solves => sound _ x fun _ => solves _

variable {model : Model} {clauses size : ℝ → ℝ}

/-- The hypothesis in this form, with any smaller numbers of clauses and of gates. -/
theorem RefutationIsHard.hard (h : RefutationIsHard model k clauses size) :
    ∀ᶠ v : ℕ in atTop, ∀ m S : ℕ, m ≤ clauses (2 ^ v) → S ≤ size (2 ^ v) → Hard k (2 ^ v) m S := by
  filter_upwards [h, eventually_ge_atTop k] with v hard large m S few small
  exact (hard.hard (large.trans Nat.lt_two_pow_self.le)).mono (Nat.le_floor few) (Nat.le_floor small)

/-! ## Solutions in `k` parts -/

/-- `Solves`, for an assignment in `k` parts. -/
def PartiteSolves (x : Fin k → Fin n → F2) (Φ : Formula k n m) : Prop := ∀ i, Distinct (Φ i) → ¬PartiteFalsifies x (Φ i)

/-- Here a circuit has to reject still more formulas. So this is the weakest form of the hypothesis, and hardness in any of
the three models implies it. -/
def PartiteHard (k n m S : ℕ) [NeZero n] : Prop :=
  ∀ A : Formula k n m → F2, HasCirc A S → (∀ Φ x, PartiteSolves x Φ → A Φ ≠ 1) → (unif _).pr (A · = 1) < 1 / 2

theorem Hard.partite (h : Hard k n m S) : PartiteHard k n m S := fun A circ sound =>
  h A circ fun Φ x => sound Φ fun _ => x

theorem PartiteHard.mono (h : PartiteHard k n m S) (fewer : m' ≤ m) (smaller : S' ≤ S) : PartiteHard k n m' S' :=
  fun A circ sound => (pr_unif_comp (law_restrict (Fin.castLE_injective fewer)) (A · = 1)).ge.trans_lt <|
    h _ ((circ.mono smaller).comp_proj (.pi fun _ => .apply _)) fun _ x solves => sound _ x fun _ => solves _

theorem RefutationIsHard.inSomeModel (h : RefutationIsHard model k clauses size) : HardInSomeModel k clauses size :=
  .inr ⟨model, h⟩

theorem HardInSomeModel.hard (h : HardInSomeModel k clauses size) :
    ∀ᶠ v : ℕ in atTop, ∀ m S : ℕ, m ≤ clauses (2 ^ v) → S ≤ size (2 ^ v) → PartiteHard k (2 ^ v) m S := by
  obtain partite | ⟨model, usual⟩ := h
  · filter_upwards [partite] with v hard m S few small
    refine PartiteHard.mono (fun A circ sound => not_le.1 fun half => ?_) (Nat.le_floor few) (Nat.le_floor small)
    exact hard A circ ⟨half, fun Φ accept ⟨x, sat⟩ => sound Φ x (fun i _ => sat i) accept⟩
  · exact usual.hard.mono fun v hard m S few small => (hard m S few small).partite

end RefutingSat
