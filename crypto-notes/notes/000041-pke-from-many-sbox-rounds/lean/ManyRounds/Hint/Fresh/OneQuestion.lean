import ManyRounds.Hint.Fresh.Collisions
import ManyRounds.Hint.Fresh.Room
import ManyRounds.Hint.Fresh.Target

/-! # Few masks of one negative question are spoiled

A mask is spoiled if a twin, another question about the same line, chooses the same position, or if its entry is hit from
elsewhere. Fewer than λ masks suffer the first fate, and fewer than 2λ the second. -/

noncomputable section
namespace ManyRounds.Freshness
open Pke Finset Function Classical

open Lists

variable {D u R j : ℕ} {C : Design D u} {L : Lists C R} {key : C.Key R}

/-- The mask's entry of the target is taken already, or another plaintext of the stage uses it. -/
def Spoiled (P : L.Placement j) (key : C.Key R) (pools : L.Pools j) (taken : Finset (Word C.K)) (m : L.Mask j) : Prop :=
  let entry (σ : L.Slot j) := aim m.1.test key j (key.state j (P.selected key pools σ))
  entry (.inl m) ∈ taken ∨ ∃ σ, σ ≠ .inl m ∧ entry σ = entry (.inl m)

private theorem half_pow {a b m : ℕ} (pos : 0 < m) (h : 2 * a * b ≤ m) (n : ℕ) :
    (a * (b * (1 / m)) : ℝ) ^ n ≤ 1 / 2 ^ n := by
  rw [← one_div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 pos) two_pos, one_mul, mul_comm, ← mul_assoc]
  exact_mod_cast h

variable (large : Large R D u)
include large

/-- Twins seldom choose the same position. -/
theorem pr_many_twins (e : L.Question j) (twins : Finset (L.Question j)) (few : #twins * repeats R D u j ^ 29 ≤ 2 ^ u) :
    (unif (L.Mask j → Fin (numPositions R D u j))).pr (fun choice => AtLeast (seedLength R D u) fun c =>
      ∃ e' ∈ twins, e' ≠ e ∧ choice (e', c) = choice (e, c)) ≤ 1 / 2 ^ seedLength R D u := by
  have rare : SuccessivelyRare (fun c (choice : L.Mask j → Fin (numPositions R D u j)) =>
      ∃ e' ∈ twins, e' ≠ e ∧ choice (e', c) = choice (e, c)) (fun c => (e, c)) 0 (#twins * (1 / numPositions R D u j)) := by
    refine ⟨by positivity, ?_, fun c choice => ?_⟩
    · rintro c c' ne - choice a ⟨e', mem, other, same⟩
      rw [update_of_ne fun h => ne (congrArg Prod.snd h), update_of_ne fun h => ne (congrArg Prod.snd h)] at same
      exact ⟨e', mem, other, same⟩
    · refine (Law.pr_mono _ (E' := fun a => ∃ e' : twins, a = choice (e'.1, c)) ?_).trans
        ((Law.pr_exists_le_card_mul_const _ fun _ => (pr_unif_eq _).le).trans (by simp))
      rintro a ⟨e', mem, other, same⟩
      rw [update_self, update_of_ne fun h => other (congrArg Prod.fst h)] at same
      exact ⟨⟨e', mem⟩, same.symm⟩
  refine (rare.pr_atLeast _).trans (half_pow (Nat.succ_pos _) (Nat.le_succ_of_le ?_) _)
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (repeats_pos ..))]
  calc _ ≤ repeats R D u j ^ 9 * #twins * repeats R D u j ^ 20 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((card_copy large).trans (Nat.pow_le_pow_right (repeats_pos ..) (by decide))))
    _ = #twins * repeats R D u j ^ 29 := by ring
    _ ≤ _ := few

/-- Fewer than 3λ masks are spoiled, except with probability 3/2^λ over the positions. -/
theorem pr_many_spoiled (pools : L.Pools j) {e : L.Question j} (negative : ¬e.Positive key)
    (few : #(onLine L key j e.test (e.test.line key j e.input)) * repeats R D u j ^ 29 ≤ 2 ^ u)
    {taken : Finset (Word C.K)} (room : (Fintype.card (L.Slot j) + #taken) * repeats R D u j ^ 11 ≤ 4 ^ u) :
    (unif (L.Placement j)).pr (fun P => P.Served key pools ∧
      AtLeast (3 * seedLength R D u) fun c => Spoiled P key pools taken (e, c)) ≤ 3 / 2 ^ seedLength R D u := by
  let point (w : Word C.K × Word C.K) := aim e.test key j (e.test.place j w e.input)
  let owns (choice : L.Mask j → Fin (numPositions R D u j)) : L.Slot j ⊕ taken → Option (Position R D u j) :=
    Sum.elim (owner choice) fun _ => none
  let shot (P : L.Placement j) : L.Slot j ⊕ taken → Word C.K :=
    Sum.elim (fun σ => aim e.test key j (key.state j (P.selected key pools σ))) Subtype.val
  have twins := (pr_unif_fst (Ξ := Position R D u j → Word C.K × Word C.K) _).le.trans (pr_many_twins large e _ few)
  have hits : (unif (L.Placement j)).pr (fun P => AtLeast (seedLength R D u + seedLength R D u) fun c =>
      ∃ υ, owns P.1 υ ≠ some (P.position (e, c)) ∧ shot P υ = point (P.2 (P.position (e, c)))) ≤
        2 * (1 / 2 ^ seedLength R D u) := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun choice => (pr_many_hits (fun c : Copy R D u j => (e.test, c, choice (e, c))) point
      (owns choice) (fun υ w => shot (choice, w) υ) (p := 1 / (4 ^ u : ℕ)) (by positivity)
      (fun _ _ h => congrArg (·.2.1) h) (fun y => ?_) ?_ _).trans
      (mul_le_mul_of_nonneg_left (half_pow (Nat.pow_pos (by decide)) ?_ _) zero_le_two)
    · exact (pr_aim_le large e.test key j e.asks.2.1 (input_eq_zero large e (large.column_spare ..)) y).trans (by simp)
    · rintro (σ | y) w w' same
      · simp only [shot, Sum.elim_inl, selected_congr choice σ w w' same]
      · simp only [shot, Sum.elim_inr]
    · rw [Fintype.card_sum, Fintype.card_coe, mul_comm]
      exact (Nat.mul_le_mul_left _ ((card_copy large).trans (Nat.pow_le_pow_right (repeats_pos ..) (by decide)))).trans room
  refine le_trans (Law.pr_mono _ ?_) ((Law.pr_or_le _ _ _).trans ((add_le_add twins hits).trans (le_of_eq ?_)))
  · rintro P ⟨served, many⟩
    refine AtLeast.split (many.imp fun _ h => ⟨by have := h.1; omega, h.2⟩) (E := fun c => Spoiled P key pools taken (e, c))
      fun c spoiled => ?_
    have own : shot P (.inl (.inl (e, c))) = point (P.2 (P.position (e, c))) :=
      (aim_selected large served (σ := .inl (e, c)) rfl).1
    rcases spoiled with mem | ⟨σ, other, same⟩
    · exact .inr ⟨.inr ⟨_, mem⟩, nofun, own⟩
    · by_cases position : owner P.1 σ = some (P.position (e, c))
      · exact .inl (twin_of_same_position large served negative other position (same.trans own))
      · exact .inr ⟨.inl σ, position, same.trans own⟩
  · simp only [div_eq_mul_inv]
    ring

end ManyRounds.Freshness
