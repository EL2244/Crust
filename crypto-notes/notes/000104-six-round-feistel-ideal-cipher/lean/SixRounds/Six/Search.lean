import SixRounds.Six.Safe
import SixRounds.Six.Faithful
import Shared.Cryptography.Ideal.Basic

/-!
# The search for the distinguisher's cipher queries

A check of the first kind is a cipher query like any other. One of the second kind is answered from the known equations if its
side has been queried, and is presumed to fail if not. Each new attempt starts with one more chain of the small closed set, so the
search ends.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] [DecidableEq K] [DecidableEq W] {M : ℕ}

/-- The queries are among the few that four points of `S` can give. -/
def Suspected (F : Point K W → W) (S : Finset (Point K W)) (asked : List (K × Bool × (W × W))) : Prop :=
  ∀ z ∈ asked, ∃ t ∈ suspects F S, t.1.query = z

/-- What the result of running the checks `ts` says about the real world. -/
def Outcome (F : Point K W → W) (A A' : List (Equation K W)) (ts : List (Check K W)) : Option (Equation K W) → Prop
  | none => A' = A ∧ ∀ t ∈ ts, ¬ (t.2 = none ∨ t.1 ∈ queried A ∧ t.2 = some (t.1.word F 6))
  | some e => queried A ⊆ queried A' ∧ (∃ t ∈ ts, t.1 = e.1) ∧ e.1 ∈ queried A' ∧ e.2 = e.1.rev F

/-- An attempt, seen from the real world. -/
abbrev scene (M : ℕ) (F : Point K W → W) (S : Finset (Point K W)) (T : Table K W) (A found : List (Equation K W))
    (z : Point K W) : Scene K W M :=
  ⟨F, {p | Defined T p}, queried A, S, attempt M T found z⟩

variable {T : Table K W} {A found : List (Equation K W)} {failed : Finset (Side K W × W)} {z : Point K W}

theorem Consistent.isAttempt {F S revealed} (con : Consistent M F S T A failed revealed) (hz : z ∈ S)
    (h : ∀ e ∈ found, e.1 ∈ queried A ∧ e.2 = e.1.rev F) : (scene M F S T A found z).IsAttempt T found z :=
  ⟨rfl, rfl, con.entries, con.nodup, fun e he => ⟨(h e he).1, (h e he).2, con.liesIn (h e he).1⟩, hz, con.closed, con.small⟩

namespace Safe
variable [Finite K] [Finite W] {S : (Point K W → W) → Finset (Point K W)} {P : (Point K W → W) → Prop}
  (large : 4 * M ^ 4 ≤ Nat.card W ^ 2)
include large

/-- **The checks** give the result that the real world calls for, apart from those that are presumed to fail. Compare Lemma
16.5. -/
theorem run_checks (ts : List (Check K W)) {Y : Option (Equation K W) → List (K × Bool × (W × W)) → Cipher K W → ℝ}
    (nonneg : ∀ r asked E, 0 ≤ Y r asked E)
    (sound : ∀ F, P F → ∀ t ∈ ts, t.2 = none ∧ t.1.LiesIn F (S F) ∨ ∃ x, t.2 = some x ∧ (t.1, x) ∈ suspects F (S F))
    (h : ∀ r asked A' failed',
      Safe M S (fun F => P F ∧ Suspected F (S F) asked ∧ Outcome F A A' ts r) T A' failed' (Y r asked)) :
    Safe M S P T A failed fun E => Y ((firstSuccess ts).run (oracleOf E)) ((firstSuccess ts).asked (oracleOf E)) E := by
  induction ts generalizing P failed Y with
  | nil => exact (h none [] A failed).mono fun F _ hF _ => ⟨hF, nofun, rfl, nofun⟩
  | cons t ts ih =>
    have few {F asked} (hF : P F) (rest : Suspected F (S F) asked) : Suspected F (S F) (t.1.query :: asked) := by
      refine List.forall_mem_cons.2 ⟨?_, rest⟩
      rcases sound F hF t (.head _) with ⟨-, l⟩ | ⟨x, -, m⟩
      exacts [⟨_, l.mem_suspects, rfl⟩, ⟨_, m, rfl⟩]
    set goOn := fun E => Y ((firstSuccess ts).run (oracleOf E)) (t.1.query :: (firstSuccess ts).asked (oracleOf E)) E
    set after := fun s => if Accepts t s then Y (some (t.1, s)) [t.1.query] else goOn with after_eq
    have after_nonneg (s E) : 0 ≤ after s E := by simp only [after]; split_ifs <;> apply nonneg
    -- What follows is safe whether the first check succeeds or fails.
    have succeeds (s A') (sub : queried A ⊆ queried A') (mem : t.1 ∈ queried A') (accepts : Accepts t s) :
        Safe M S (fun F => P F ∧ s = t.1.rev F) T A' failed (after s) := by
      rw [show after s = _ from ite_eq_left accepts]
      exact (h _ _ _ _).mono fun F _ hF _ => ⟨hF.1, few hF.1 nofun, sub, ⟨t, .head _, rfl⟩, mem, hF.2⟩
    have fails (failed) :
        Safe M S (fun F => P F ∧ ¬ (t.2 = none ∨ t.1 ∈ queried A ∧ t.2 = some (t.1.word F 6))) T A failed goOn := by
      refine ih (Y := fun r asked => Y r (t.1.query :: asked)) (fun _ _ => nonneg _ _)
        (fun F hF t' m => sound F hF.1 t' (.tail _ m)) fun r asked A' failed' => (h _ _ _ _).mono ?_
      rintro F _ ⟨⟨hF, no⟩, rest, outcome⟩ -
      refine ⟨hF, few hF rest, ?_⟩
      cases r with
      | none => exact ⟨outcome.1, List.forall_mem_cons.2 ⟨no, outcome.2⟩⟩
      | some e => exact ⟨outcome.1, outcome.2.1.imp fun _ m => ⟨.tail _ m.1, m.2⟩, outcome.2.2⟩
    suffices Safe M S P T A failed fun E => after (across E t.1) E by
      refine (congrArg _ (funext fun E => ?_)).mp this
      by_cases accepts : Accepts t (t.1.opposite (oracleOf E t.1.query))
      · simp only [after, across, firstSuccess, QueryAlg.run, QueryAlg.asked, ite_eq_left accepts]
      · simp only [after, across, firstSuccess, QueryAlg.run, QueryAlg.asked, ite_eq_right accepts, goOn]
    -- The check is of the first kind, or of the second kind at a side that has been queried or has not.
    rcases target : t.2 with _ | x
    · exact query (fun F hF => by simpa [target] using sound F hF t (.head _)) after_nonneg
        fun s A' sub mem => succeeds s A' sub mem (.inl target)
    by_cases old : t.1 ∈ queried A
    · refine old_query old fun s => ?_
      by_cases accepts : Accepts t s
      · exact succeeds s A (fun _ => id) old accepts
      rw [show after s = _ from ite_eq_right accepts]
      exact (fails _).mono fun F _ hF _ => ⟨hF.1, fun yes => accepts (yes.imp_right fun yes => hF.2 ▸ yes.2)⟩
    · exact presume large old (x := x) (fun F hF => by simpa [target] using sound F hF t (.head _)) (fun _ => after_nonneg _ _)
        (fun E ne => by rw [show after _ = goOn from ite_eq_right (by simp [Accepts, target, ne.symm])])
        ((fails _).mono fun F _ hF _ => ⟨hF, by simp [target, old]⟩)

/-- **The search** ends with an attempt whose checks find nothing new. -/
theorem run_search (m : ℕ) {Y : List (Equation K W) → List (K × Bool × (W × W)) → Cipher K W → ℝ}
    (nonneg : ∀ r asked E, 0 ≤ Y r asked E) (hz : ∀ F, P F → z ∈ S F)
    (true_found : ∀ F, P F → ∀ e ∈ found, e.1 ∈ queried A ∧ e.2 = e.1.rev F) (nodup : (found.map (·.1)).Nodup)
    (enough : M ^ 2 < m + found.length)
    (h : ∀ found asked A failed, Safe M S (fun F => P F ∧ Suspected F (S F) asked ∧
      (scene M F (S F) T A found z).IsAttempt T found z ∧ (scene M F (S F) T A found z).AllFound found)
        T A failed (Y found asked)) :
    Safe M S P T A failed fun E =>
      Y ((search M T z m found).run (oracleOf E)) ((search M T z m found).asked (oracleOf E)) E := by
  induction m generalizing P A failed found Y with
  | zero =>
    -- A chain is determined by two points of `S`, so this many cannot have been found.
    refine of_possible (fun _ => nonneg _ _ _) fun F _ hF con => absurd enough (not_lt.2 ?_)
    have := Finset.card_le_card_of_injOn (s := (found.map (·.1)).toFinset) (t := S F ×ˢ S F) (fun c => (c.point F 1, c.point F 2))
      (fun c hc => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
        have := con.liesIn (true_found F hF e he).1
        exact Finset.mem_product.2 ⟨this 1 (by omega), this 2 (by omega)⟩)
      fun c _ c' _ e => Side.eq_of_points 1 (congrArg Prod.fst e) (congrArg Prod.snd e)
    rw [List.toFinset_card_of_nodup nodup, List.length_map, Finset.card_product] at this
    rw [zero_add, sq]
    exact this.trans (Nat.mul_le_mul con.small con.small)
  | succ m ih =>
    set ts := (checks (attempt M T found z)).filter fun t => ∀ e ∈ found, e.1 ≠ t.1
    set next : Option (Equation K W) → WithCipher K W _ := fun r => r.elim (.ret found) fun e => search M T z m (e :: found)
    rw [show search M T z (m + 1) found = (firstSuccess ts).bind next from congrArg _ (funext fun r => by cases r <;> rfl)]
    simp only [QueryAlg.run_bind, QueryAlg.asked_bind]
    refine (run_checks large ts (P := fun F => P F ∧ (scene M F (S F) T A found z).IsAttempt T found z)
      (Y := fun r asked E => Y ((next r).run (oracleOf E)) (asked ++ (next r).asked (oracleOf E)) E) (fun _ _ _ => nonneg _ _ _)
      (fun F hF t ht => hF.2.sound.of_check hF.2.closed (List.mem_filter.1 ht).1) ?_).mono
      fun F _ hF con => ⟨hF, con.isAttempt (hz F hF) (true_found F hF)⟩
    rintro (_ | e) asked A' failed'
    · refine (h found (asked ++ []) A' failed').mono ?_
      rintro F _ ⟨⟨hF, att⟩, few, rfl, none⟩ -
      exact ⟨hF, by simpa using few, att, fun t ht yes => by_contra fun n =>
        none t (List.mem_filter.2 ⟨ht, decide_eq_true fun e he eq => n ⟨e, he, eq⟩⟩) yes⟩
    refine of_possible (fun _ => nonneg _ _ _) ?_
    rintro _ _ ⟨-, -, -, ⟨t, ht, same⟩, -⟩ -
    refine ih (found := e :: found) (Y := fun r later => Y r (asked ++ later)) (fun _ _ => nonneg _ _)
      (fun F hF => hz F hF.1.1) ?_ ?_ (by rw [List.length_cons]; omega) fun _ _ _ _ => (h _ _ _ _).mono
      fun F _ hF _ => ⟨hF.1.1.1, List.forall_mem_append.2 ⟨hF.1.2.1, hF.2.1⟩, hF.2.2⟩
    · rintro F ⟨⟨hF, -⟩, -, sub, -, new⟩
      exact List.forall_mem_cons.2 ⟨new, fun e he => (true_found F hF e he).imp_left (sub ·)⟩
    · refine List.nodup_cons.2 ⟨fun m => ?_, nodup⟩
      obtain ⟨e', he', eq⟩ := List.mem_map.1 m
      exact of_decide_eq_true (List.mem_filter.1 ht).2 e' he' (eq.trans same.symm)

end Safe

end SixRounds.Six
