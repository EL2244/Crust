import Mathlib
import BlockCiphers.ShortWitnesses.Assumptions.PredicatesAsFormulas
import Foundations.Prob.Isolation

/-! The Valiant–Vazirani isolation lemma for strings of Booleans (`affine_isolate`). By Adleman's argument, a short list
of systems of affine equations then serves all instances at once (`exists_isolating`). -/

namespace SizeBridge
open Pke Finset
open scoped Classical

variable {v : ℕ}

/-- An affine equation in v variables: its coefficients and its right-hand side. -/
abbrev Row (v : ℕ) : Type := (Fin v → Bool) × Bool

/-- The equation r holds at x. -/
def onRow (r : Row v) (x : Fin v → Bool) : Prop := dot (List.finRange v) r.1 x = r.2

private def toBool : F2 ≃ Bool := ⟨fun a => a == 1, fun b => bif b then 1 else 0, by decide, by decide⟩

private theorem dot_toBool {I : Type} (l : List I) (a x : I → F2) :
    dot l (fun i => toBool (a i)) (fun i => toBool (x i)) = toBool (l.map fun i => a i * x i).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have step : ∀ a x s : F2, xor (toBool a && toBool x) (toBool s) = toBool (a * x + s) := by decide
    rw [List.map_cons, List.sum_cons, ← step, ← ih]; rfl

private theorem exists_row (a : Option (Idx (Fin v → F2)) → F2) :
    ∃ r : Row v, ∀ x : Fin v → F2, onRow r (fun i => toBool (x i)) ↔ 1 + affForm a (bits x) = 1 := by
  refine ⟨(fun i => toBool (a (some ⟨i, ()⟩)), toBool (a none)), fun x => ?_⟩
  have e : ∑ j, a (some j) * bits x j = ∑ i, a (some ⟨i, ()⟩) * x i :=
    Fintype.sum_equiv (ι := Idx (Fin v → F2)) (Equiv.sigmaPUnit (Fin v)) _ _ fun _ => rfl
  rw [onRow, dot_toBool, ← Fin.sum_univ_def, affForm_eq, e]
  exact (by decide : ∀ s c : F2, toBool s = toBool c ↔ 1 + (c + s) = 1) _ _

/-- A random system of v + 1 affine equations often leaves exactly one solution of a satisfiable predicate. -/
theorem affine_isolate (v : ℕ) : ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (rows : Ω → List (Row v)),
    (∀ ω, (rows ω).length = v + 1) ∧ ∀ P : (Fin v → Bool) → Prop, (∃ x, P x) →
      1 / (8 * (v + 1) : ℝ) ≤ (unif Ω).pr fun ω => ∃! x, P x ∧ ∀ r ∈ rows ω, onRow r x := by
  obtain ⟨Ω, fin, ne, h, isolates⟩ := exists_isolation_unique (Fin v → F2)
  choose row hrow using exists_row (v := v)
  have length : len (Fin v → F2) = v := by simp
  let e : (Fin v → F2) ≃ (Fin v → Bool) := Equiv.piCongrRight fun _ => toBool
  refine ⟨Ω, fin, ne, fun ω => List.ofFn fun i => row (h ω i), fun ω => by rw [List.length_ofFn, length], fun P ⟨x, hx⟩ => ?_⟩
  refine le_trans (by rw [length]) ((isolates {x | P (e x)} ⟨e.symm x, by simpa using hx⟩).trans (Law.pr_mono _ fun ω one => ?_))
  have zero (x : Fin v → F2) : zeroSet (h ω) x = 1 ↔ ∀ r ∈ List.ofFn fun i => row (h ω i), onRow r (e x) := by
    rw [List.forall_mem_ofFn_iff, zeroSet,
      ← F2.prod_eq_ite _ _ (c := ∀ i, onRow (row (h ω i)) (e x)) (forall_congr' fun i => (hrow _ x).trans (by simp))]
    simp
  rw [← e.existsUnique_congr_right]
  simpa only [mem_filter, mem_univ, true_and, zero] using (singleton_iff_unique_mem _).1 (card_eq_one.1 one)

/-- For fewer than 2^t predicates, there are 8(v + 1)t systems such that every satisfiable predicate has exactly one
solution under one of them. -/
theorem exists_isolating {Y : Type} [Fintype Y] {t : ℕ} (P : Y → (Fin v → Bool) → Prop) (ht : Fintype.card Y < 2 ^ t) :
    ∃ Q : List (List (Row v)), Q.length = 8 * (v + 1) * t ∧ (∀ l ∈ Q, l.length = v + 1) ∧
      ∀ y, (∃ x, P y x) → ∃ l ∈ Q, ∃! x, P y x ∧ ∀ r ∈ l, onRow r x := by
  obtain ⟨Ω, _, _, rows, length, isolates⟩ := affine_isolate v
  have rare (y : {y // ∃ x, P y x}) :
      ((unif (Fin (8 * (v + 1) * t) → Ω)).pr fun ω => ∀ q, ¬∃! x, P y x ∧ ∀ r ∈ rows (ω q), onRow r x) ≤ (1 / 2) ^ t := by
    rw [pr_unif_forall fun ω => ¬∃! x, P y x ∧ ∀ r ∈ rows ω, onRow r x, Fintype.card_fin, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg _ _) _) ?_ t
    calc _ ≤ (1 - 1 / ((8 * (v + 1) : ℕ) : ℝ)) ^ (8 * (v + 1)) :=
          pow_le_pow_left₀ (Law.pr_nonneg _ _) (by rw [Law.pr_not]; push_cast; linarith [isolates _ y.2]) _
      _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 (by omega))
      _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
  obtain ⟨ω, good⟩ := Law.exists_forall_not _ ((sum_le_card_nsmul _ _ _ fun y _ => rare y).trans_lt (by
    rw [nsmul_eq_mul, one_div_pow, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast (Fintype.card_subtype_le _).trans_lt ht))
  refine ⟨List.ofFn fun q => rows (ω q), List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => length _, fun y h => ?_⟩
  obtain ⟨q, hq⟩ := Classical.not_forall_not.1 (good ⟨y, h⟩)
  exact ⟨_, List.mem_ofFn.2 ⟨q, rfl⟩, hq⟩

end SizeBridge
