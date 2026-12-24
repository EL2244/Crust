import NoAdvice.Method.Clock
import Foundations.Math.Rank
import Foundations.PolyTime.Search.Numbering
import Foundations.PolyTime.Calculus.Finset

/-! # Computing in an acyclic graph

A proof for circuits needs only that the gates of a circuit can be ordered and have values. An algorithm finds both by
repeating one parallel round as many times as there are gates. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Finset

variable {α : Type} {e : α → Unif.Tree} {ι β : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (β a)]

/-- A rank for an acyclic relation: count the numbers t for which a chain of length t ends at the given vertex. -/
theorem exists_ptime_rank {R : ∀ a, ι a → ι a → Prop} (hι : Listed e ι)
    (hR : PDec (ext (ext e ι) fun p => ι p.1) fun q => R q.1.1 q.1.2 q.2)
    (acyclic : ∀ a, ∃ rk : ι a → ℕ, ∀ i j, R a i j → rk j < rk i) :
    ∃ rk : ∀ a, ι a → ℕ, PTime (ext e ι) (fun p => rk p.1 p.2) ∧ ∀ a i j, R a i j → rk a j < rk a i := by
  classical
  obtain ⟨S, hS, zero, succ⟩ : ∃ S : ∀ a, ℕ → Finset (ι a), PTime (ext e fun _ => ℕ) (fun p => S p.1 p.2) ∧
      (∀ a i, i ∈ S a 0) ∧ ∀ a t i, i ∈ S a (t + 1) ↔ ∃ j, j ∈ S a t ∧ R a i j := by
    have small : Bounded e fun a => Finset (ι a) := by ptime
    exact ⟨fun a t => (fun S => univ.filter fun i => ∃ j, j ∈ S ∧ R a i j)^[t] univ, by ptime, fun _ => mem_univ,
      fun a t i => by simp only [Function.iterate_succ_apply', mem_filter, mem_univ, true_and]⟩
  refine ⟨fun a i => ((range (Fintype.card (ι a))).filter fun t => i ∈ S a t).card, by ptime, fun a i j edge => ?_⟩
  obtain ⟨rk, hrk⟩ := acyclic a
  obtain ⟨place, mono⟩ := exists_equivFin_lt_of_rank_lt rk
  have short (t) : ∀ j ∈ S a t, t ≤ place j := by
    induction t with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ t ih =>
      intro j mem
      obtain ⟨l, mem, edge⟩ := (succ ..).1 mem
      exact Nat.succ_le_of_lt ((ih l mem).trans_lt (mono _ _ (hrk _ _ edge)))
  refine (card_image_of_injective _ Nat.succ_injective).symm.trans_lt
    (card_lt_card ⟨fun t shifted => ?_, fun sub => ?_⟩)
  · obtain ⟨t, mem, rfl⟩ := mem_image.1 shifted
    have next := (succ a t i).2 ⟨j, (mem_filter.1 mem).2, edge⟩
    exact mem_filter.2 ⟨mem_range.2 ((short _ _ next).trans_lt (place i).2), next⟩
  · simpa using @sub 0 (mem_filter.2 ⟨mem_range.2 (place i).pos, zero a i⟩)

/-- The solution x of an acyclic system of equations x = F x is computed. -/
theorem ptime_of_acyclic {F : ∀ a, (ι a → β a) → ι a → β a} {x : ∀ a, ι a → β a} {start : ∀ a, β a} (hι : Listed e ι)
    (hβ : Bounded e β) (hs : PTime e start) (hF : PTime (ext e fun a => ι a → β a) fun p => F p.1 p.2)
    (solves : ∀ a i, x a i = F a (x a) i)
    (acyclic : ∀ a, ∃ rk : ι a → ℕ, ∀ i y y', (∀ j, rk j < rk i → y j = y' j) → F a y i = F a y' i) : PTime e x := by
  refine PTime.congr (f := fun a => (F a)^[Fintype.card (ι a)] fun _ => start a) (by ptime)
    fun a => funext fun i => ?_
  obtain ⟨rk, hrk⟩ := acyclic a
  obtain ⟨place, mono⟩ := exists_equivFin_lt_of_rank_lt rk
  suffices ∀ t i, (place i).val < t → x a i = (F a)^[t] (fun _ => start a) i from this _ i (place i).2
  intro t
  induction t with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ t ih =>
    intro i lt
    rw [Function.iterate_succ_apply', solves]
    exact hrk _ _ _ fun j less => ih j (lt_of_lt_of_le (mono _ _ less) (Nat.le_of_lt_succ lt))

end NoAdvice
