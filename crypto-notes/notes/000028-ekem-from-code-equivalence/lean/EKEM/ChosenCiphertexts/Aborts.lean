import EKEM.ChosenCiphertexts.Runs
import Shared.Probability.Basic

/-! # Families of results that may abort -/

noncomputable section
namespace EKEM

variable {U : ℕ} {α β : Type} {x : Fin U → Option α}

theorem allSome_eq_some {y : Fin U → α} : allSome x = some y ↔ ∀ i, x i = some (y i) := by
  simp only [allSome, Option.dite_none_right_eq_some, Option.some.injEq]
  exact ⟨by rintro ⟨h, rfl⟩ i; simp, fun h => ⟨by simp [h], by simp [h]⟩⟩

theorem allSome_map (g : Fin U → α → β) : allSome (fun i => (x i).map (g i)) =
    (allSome x).map fun y i => g i (y i) := by
  by_cases h : ∀ i, (x i).isSome <;> simp [allSome, h]

theorem mapM_ofFn (x : Fin U → Option α) : (List.ofFn x).mapM id = (allSome x).map List.ofFn := by
  have lists (l : List (Option α)) (l' : List α) : l.mapM id = some l' ↔ l = l'.map some := by
    induction l generalizing l' with
    | nil => simp
    | cons a l ih => cases l' <;> cases a <;> simp [Option.bind_eq_some_iff, ih, and_comm]
  cases h : allSome x with
  | some y => exact (lists _ _).2 (by rw [funext (allSome_eq_some.1 h), List.map_ofFn]; rfl)
  | none =>
    refine Option.eq_none_iff_forall_ne_some.2 fun l eq => ?_
    have all (i) : (x i).isSome := by
      obtain ⟨a, -, ha⟩ := List.mem_map.1 ((lists _ _).1 eq ▸ List.mem_ofFn.2 ⟨i, rfl⟩)
      rw [← ha]; rfl
    simp [allSome, all] at h

theorem ex_option_elim (μ : Law β) (o : Option α) (φ : β → α → ℝ) :
    μ.ex (fun b => o.elim 0 (φ b)) = o.elim 0 fun a => μ.ex (φ · a) := by
  cases o <;> simp

end EKEM
