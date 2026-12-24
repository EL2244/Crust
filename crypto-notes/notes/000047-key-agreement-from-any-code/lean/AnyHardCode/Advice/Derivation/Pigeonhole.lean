import AnyHardCode.Calculus.Counting.Merge
import AnyHardCode.Tactic.Efficient

/-! # The pigeonhole principle

**Lemma 10.2.** Each pigeon occupies at least one hole. Unless two pigeons meet, these counts add up to more than the number of
holes. We count with the threshold gates of `Calculus/Counting`. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity

/-- A field with at least `n` elements can be found in time polynomial in `n`. -/
theorem exists_fields : ∃ E : ℕ → Extension F2, Extension.Efficient enc E ∧ ∀ n, n ≤ (allOf (E n).K).length := by
  obtain ⟨E, time, dim⟩ := Extension.exists_efficient (e := enc) (k := fun n => Nat.log 2 n + 1) (.const F2) (by polytime)
    (fun _ => Nat.succ_pos _) <| (((PTime.pbound .self).add (.const 1)).mul (.const 2)).of_le fun n => by
      simpa [pow_succ] using Nat.pow_log_le_add_one 2 n
  exact ⟨E, time, fun n => by simpa [Module.card_fintype (E n).basis, dim] using (Nat.lt_pow_succ_log_self one_lt_two n).le⟩

/-- The holes are labeled by the first elements of such a field. -/
def labelHoles (P : Type) [Fintype P] [Coded P] [DecidableEq P] : Holes F2 P where
  E := exists_fields.choose (Fintype.card P)
  label p := (allOf _).get ⟨(allOf P).idxOf p, (idxOf_allOf_lt p).trans_le (exists_fields.choose_spec.2 _)⟩
  injective _ _ same := idxOf_allOf_injective (congrArg Fin.val (nodup_allOf.injective_get same))

efficient labelHoles by
  have field := exists_fields.choose_spec.1.pull _ (PTime.fintypeCard hP)
  exact ⟨field, by by_parts⟩

open Classical in
/-- If there are more pigeons than holes, then two of them share a hole. -/
@[efficient] def pigeonhole {ι P : Type} [Fintype ι] [Coded ι] [Fintype P] [Coded P] (sits : ι → P → Line F2) (Ψ : Line F2)
    (many : Fintype.card P < Fintype.card ι) (clash : ∀ i j, i ≠ j → ∀ p, sits i p ⋏ sits j p ⊢ Ψ) : (⋀ i, ⋁ p, sits i p) ⊢ Ψ :=
  inGate _ (fun i => (labelHoles P).one (fun p => sits i p) Ψ) ≫
  (labelHoles P).mergeAll 1 (Nat.clog 2 (Fintype.card ι)) sits Ψ (fun J p => ⋁ i : J, sits i.1 p) one_pos many.pos
    (Nat.le_pow_clog one_lt_two _) (fun J i mem p => disjunct (fun i : J => sits i.1 p) ⟨i, mem⟩)
    (fun J j new p => derive some & other => some.cases fun i one => clash i.1 j (ne_of_mem_of_not_mem i.2 new) p ⟮one, other⟯) ≫
  (labelHoles P).overflow _ _ Ψ (by rwa [one_mul])

end AnyHardCode.Advice
