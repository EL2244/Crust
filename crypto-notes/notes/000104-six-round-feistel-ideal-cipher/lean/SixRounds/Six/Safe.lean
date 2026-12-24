import SixRounds.Six.Calls
import SixRounds.Six.NewChain
import SixRounds.Six.Sound
import SixRounds.Six.Ideal

/-!
# Comparing the two worlds from a common position

A position consists of the simulator's table `T`, the equations `A` that the cipher is known to satisfy, and the checks that
have been presumed to fail. It is *safe* for an event `P` of the real world and a payoff `Y` of the ideal world if, from
there on, `P` is no more likely than `Y` is worth.

We reason backwards: a position is safe if all those that can follow it are. This takes the place of the games and
transcripts of the paper's Section 16. This file has the step for a cipher query, and `Six.Respond` the one for a round
query.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W]

/-- The network takes one side of a chain to the other. -/
theorem Side.opposite_feistel (F : Point K W → W) (c : Side K W) : c.opposite (feistel F c.query) = c.rev F := by
  obtain ⟨_ | _, k, x, y⟩ := c
  · simp only [query, feistel, Fin.foldr_succ, Fin.foldr_zero, ZModModule.sub_eq_add]; rfl
  · simp only [query, feistel, Fin.foldl_succ, Fin.foldl_zero]; rfl

/-- The network is one of the ciphers. -/
theorem exists_cipher (F : Point K W → W) : ∃ E : Cipher K W, ∀ c, across E c = c.rev F := by
  obtain ⟨E, hE⟩ : ∃ E : Cipher K W, feistel F = oracleOf E := ⟨_, feistel_eq_oracleOf F⟩
  exact ⟨E, fun c => by rw [across, ← hE, Side.opposite_feistel]⟩

variable [DecidableEq K] [DecidableEq W]

/-- The real world with the round functions `F` can be in the position, with these expressions revealed, and all that has happened
lies in the small closed set `S`. -/
structure Consistent (M : ℕ) (F : Point K W → W) (S : Finset (Point K W)) (T : Table K W) (A : List (Equation K W))
    (failed : Finset (Side K W × W)) (revealed : List (Expr K W)) : Prop where
  closed : Closed F S
  small : S.card ≤ M
  entries : ∀ u ∈ T, F u.1 = u.2 ∧ u.1 ∈ S
  nodup : (T.map (·.1)).Nodup
  chains : ∀ e ∈ A, e.2 = e.1.rev F ∧ e.1.LiesIn F S
  failed : failed ⊆ suspects F S
  invariant : Invariant F {p | Defined T p} (queried A)
  keeps : ∀ δ, Perturbs F {p | Defined T p} (queried A) δ → Keeps F revealed δ

/-- The cost of the checks that may still be presumed to fail. -/
def reserve (M : ℕ) (failed : Finset (Side K W × W)) : ℝ := (2 * M ^ 4 - failed.card : ℕ) * (2 / Nat.card W)

/-- From the position, the probability of `P` in the real world is at most the value of `Y` in the ideal world, apart from
coincidences and the reserve. -/
def Safe [Finite K] [Finite W] (M : ℕ) (S : (Point K W → W) → Finset (Point K W)) (P : (Point K W → W) → Prop) (T : Table K W)
    (A : List (Equation K W)) (failed : Finset (Side K W × W)) (Y : Cipher K W → ℝ) : Prop :=
  ∀ revealed, AtMost (fun F => ↑(S F)) revealed (fun F => P F ∧ Consistent M F (S F) T A failed revealed)
    (value A failed Y + reserve M failed)

variable {M : ℕ} {T : Table K W} {A : List (Equation K W)} {failed : Finset (Side K W × W)} {c : Side K W}

theorem Consistent.liesIn {F S revealed} (h : Consistent M F S T A failed revealed) (hc : c ∈ queried A) : c.LiesIn F S := by
  obtain ⟨e, he, rfl | rfl⟩ := hc
  exacts [(h.chains e he).2, (h.chains e he).1 ▸ (h.chains e he).2.rev]

theorem Consistent.usedCalls_readIn {F S revealed} (h : Consistent M F S T A failed revealed) :
    ∀ a ∈ usedCalls {p | Defined T p} (queried A), (Expr.call a.1 a.2.1 a.input).ReadsIn F S :=
  Six.usedCalls_readIn (fun _ ⟨u, hu, e⟩ => e ▸ (h.entries u hu).2) fun _ => h.liesIn

/-- Barring a coincidence, the last two values on the chain of a new query have not been used, and the invariant is kept. -/
theorem Consistent.new_chain [Finite K] [Finite W] {F S revealed} (con : Consistent M F S T A failed revealed)
    (new : c ∉ queried A) (generic : NoCoincidence F revealed (usedCalls {p | Defined T p} (queried A) ∪ c.calls)) :
    c.point F 5 ∉ used F {p | Defined T p} (queried A) ∧ c.point F 6 ∉ used F {p | Defined T p} (queried A) ∧
      Invariant F {p | Defined T p} (insert c (insert (c.rev F) (queried A))) := by
  obtain ⟨shift, tracks, inputs⟩ := generic.tracks con.keeps
  have own (δ) (hδ : Perturbs F {p | Defined T p} (queried A) δ) (j) (hj : 1 ≤ j ∧ j ≤ 6) :
      shift δ (c.word F j) = c.drift F δ j := by
    simpa [Point.input] using inputs _ ⟨j, hj, rfl⟩ δ hδ
  refine ⟨con.invariant.late_unused tracks new own 5, con.invariant.late_unused tracks new own 6,
    con.invariant.new_chain tracks new own ?_⟩
  simp only [Side.calls, Set.image_image, site, Point.input, Side.val_expr]
  rfl

namespace Safe
variable [Finite K] [Finite W] {S : (Point K W → W) → Finset (Point K W)} {P P' : (Point K W → W) → Prop} {Y Y' : Cipher K W → ℝ}

omit [Module F2 W] in
theorem mono (h : Safe M S P' T A failed Y) (imp : ∀ F revealed, P F → Consistent M F (S F) T A failed revealed → P' F) :
    Safe M S P T A failed Y :=
  fun revealed => (h revealed).mono (fun F hF => ⟨imp F revealed hF.1 hF.2, hF.2⟩) le_rfl

omit [Module F2 W] in
/-- We may assume that the real world can be in the position. -/
theorem of_possible (nonneg : ∀ E, 0 ≤ Y E)
    (h : ∀ F revealed, P F → Consistent M F (S F) T A failed revealed → Safe M S P T A failed Y) : Safe M S P T A failed Y := by
  intro revealed
  by_cases ex : ∃ F, P F ∧ Consistent M F (S F) T A failed revealed
  · exact ex.elim fun F hF => h F revealed hF.1 hF.2 revealed
  · exact .trivial (add_nonneg (value_nonneg nonneg) (by unfold reserve; positivity)) fun F hF => (ex ⟨F, hF⟩).elim

/-- Every position is safe for the full payoff. -/
theorem one : Safe M S P T A failed fun _ => 1 := fun revealed => by
  have : 0 ≤ reserve M failed := by unfold reserve; positivity
  refine .trivial (add_nonneg (value_nonneg fun _ => zero_le_one) this) fun F hF => ?_
  obtain ⟨E, hE⟩ := exists_cipher F
  rw [value_one (E := E) fun e he => (hE _).trans (hF.2.chains e he).1.symm]
  linarith

/-- A check at a side that has not been queried may be presumed to fail. -/
theorem presume (large : 4 * M ^ 4 ≤ Nat.card W ^ 2) {x : W} (new : c ∉ queried A)
    (suspect : ∀ F, P F → (c, x) ∈ suspects F (S F)) (nonneg : ∀ E, 0 ≤ Y E) (same : ∀ E, (across E c).inner ≠ x → Y' E = Y E)
    (h : Safe M S P T A (insert (c, x) failed) Y') : Safe M S P T A failed Y := by
  refine of_possible nonneg fun F _ hF con revealed => (h revealed).mono
    (fun F hF => ⟨hF.1, { hF.2 with failed := Finset.insert_subset (suspect F hF.1) hF.2.failed }⟩) ?_
  by_cases old : (c, x) ∈ failed
  · rw [Finset.insert_eq_of_mem old, value_congr fun E _ fails => same E (fails _ old)]
  have few : (suspects F (S F)).card ≤ 2 * M ^ 4 := (card_suspects _).trans (by gcongr; exact con.small)
  have room := (Finset.card_le_card (Finset.insert_subset (suspect F hF) con.failed)).trans few
  have := value_insert_le (failed := failed) new (sides := (suspects F (S F)).image (·.1))
    (fun c hc => Finset.mem_image.2 ⟨_, (con.liesIn hc).mem_suspects, rfl⟩)
    (by have := Finset.card_image_le (s := suspects F (S F)) (f := (·.1)); omega) nonneg same
  rw [Finset.card_insert_of_notMem old] at room
  rw [reserve, reserve, Finset.card_insert_of_notMem old,
    show 2 * M ^ 4 - failed.card = 2 * M ^ 4 - (failed.card + 1) + 1 by omega, Nat.cast_succ]
  linarith

/-- A new cipher query reveals two hidden words in the real world, and the ideal cipher is at least as likely to give them. -/
theorem new_query {Y : Side K W → Cipher K W → ℝ} (new : c ∉ queried A) (liesIn : ∀ F, P F → c.LiesIn F (S F))
    (nonneg : ∀ s E, 0 ≤ Y s E) (h : ∀ s, Safe M S (fun F => P F ∧ s = c.rev F) T ((c, s) :: A) failed (Y s)) :
    Safe M S P T A failed fun E => Y (across E c) E := by
  intro revealed
  refine AtMost.mono (v' := (unif W).ex fun x₆ => (unif W).ex fun x₇ =>
    value ((c, c.far (x₆, x₇)) :: A) failed (Y (c.far (x₆, x₇))) + reserve M failed) ?_ (fun _ => id)
    (by simpa [Law.ex_add] using ex_value_query_le (A := A) (failed := failed) c nonneg)
  have only_at (F : Point K W → W) (i j) (hi : 1 ≤ i ∧ i ≤ 6) (hj : 1 ≤ j ∧ j ≤ 6) :
      only (c.point F i) (c.point F j) = if j = i then 1 else 0 := by
    split_ifs with e
    exacts [e ▸ only_self _, only_of_ne fun same => e (by simpa using Side.position_eq same hj hi)]
  -- Assume that there is no coincidence, and reveal the two words of the answer.
  refine .generic (usedCalls {p | Defined T p} (queried A) ∪ c.calls)
    ((usedCalls_finite (T := {p | Defined T p}) (C := Set.univ)).subset ?_)
    (fun F hF a ha => ha.elim (hF.2.usedCalls_readIn a) ((liesIn F hF.1).calls_readIn a)) ?_
  · rintro a ((ha | ⟨c, -, ha⟩) | ha)
    exacts [.inl ha, .inr ⟨c, trivial, ha⟩, .inr ⟨c, trivial, ha⟩]
  refine .reveal (c.expr 6) _ (fun F hF => (liesIn F hF.1.1).readsIn 6 (by omega)) (fun F ⟨⟨_, con⟩, generic⟩ =>
    ⟨_, con.keeps _ (perturbs_only (con.new_chain new generic).1), by simp [Side.drift, only_at]⟩) fun x₆ => ?_
  refine .reveal (c.expr 7) _ (fun F hF => (liesIn F hF.1.1.1).readsIn 7 le_rfl) (fun F ⟨⟨⟨_, con⟩, generic⟩, _⟩ =>
    ⟨_, List.forall_mem_cons.2 ⟨by simp [Side.drift, only_at], con.keeps _ (perturbs_only (con.new_chain new generic).2.1)⟩,
      by simp [Side.drift, only_at]⟩) fun x₇ => (h _ _).mono ?_ le_rfl
  -- The new position is consistent.
  rintro F ⟨⟨⟨⟨hF, con⟩, generic⟩, rfl⟩, rfl⟩
  rw [show c.far ((c.expr 6).val F, (c.expr 7).val F) = c.rev F by simp [Side.far, Side.rev]]
  have sides : queried ((c, c.rev F) :: A) = insert c (insert (c.rev F) (queried A)) := Set.ext fun s => by
    simp only [queried, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_insert_iff, or_assoc, @eq_comm _ s]
  refine ⟨⟨hF, rfl⟩, con.closed, con.small, con.entries, con.nodup, List.forall_mem_cons.2 ⟨⟨rfl, liesIn F hF⟩, con.chains⟩,
    con.failed, sides ▸ (con.new_chain new generic).2.2, fun δ hδ => ?_⟩
  rw [sides] at hδ
  simp only [Keeps, List.forall_mem_cons, Side.change_expr]
  exact ⟨(hδ.drift_rev (.inl rfl) (i := 0) rfl).symm, (hδ.drift_rev (.inl rfl) (i := 1) rfl).symm,
    con.keeps δ (hδ.anti (fun _ => id) fun _ m => .inr (.inr m))⟩

/-- A repeated cipher query has the same answer in both worlds. -/
theorem old_query {Y : Side K W → Cipher K W → ℝ} (old : c ∈ queried A)
    (h : ∀ s, Safe M S (fun F => P F ∧ s = c.rev F) T A failed (Y s)) : Safe M S P T A failed fun E => Y (across E c) E := by
  obtain ⟨s, mem, answer⟩ := exists_of_queried old
  intro revealed
  rw [value_congr (Y' := Y s) fun E agrees _ => by rw [answer E agrees]]
  refine (h s).mono (fun F _ hF con => ⟨hF, ?_⟩) revealed
  rcases mem with mem | mem
  exacts [(con.chains _ mem).1, by rw [show c = s.rev F from (con.chains _ mem).1, Side.rev_rev]]

/-- **A cipher query** at a chain of `S`. -/
theorem query {Y : Side K W → Cipher K W → ℝ} (liesIn : ∀ F, P F → c.LiesIn F (S F)) (nonneg : ∀ s E, 0 ≤ Y s E)
    (h : ∀ s A', queried A ⊆ queried A' → c ∈ queried A' → Safe M S (fun F => P F ∧ s = c.rev F) T A' failed (Y s)) :
    Safe M S P T A failed fun E => Y (across E c) E := by
  by_cases old : c ∈ queried A
  · exact old_query old fun s => h s A (fun _ => id) old
  · exact new_query old liesIn nonneg fun s => h s _ (fun _ ⟨e, he, on⟩ => ⟨e, .tail _ he, on⟩) ⟨_, .head _, .inl rfl⟩

end Safe

end SixRounds.Six
