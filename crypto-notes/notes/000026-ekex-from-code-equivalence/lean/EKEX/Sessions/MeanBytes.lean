import EKEX.Sessions.Correctness
import Shared.Complexity.Circuit.Bool

/-! # A session seldom needs a second batch -/

noncomputable section
namespace EKEX
open Complexity Function
variable {P : Protocol}

/-- How many batches of the list it takes to reach an accepted one. -/
def Protocol.attempts (P : Protocol) (B : Fin 8 → Batch P.Messages P.runs) : List (Fin 8) → ℕ
  | [] => 0
  | l :: later => (if P.Accepts (B l) then 0 else attempts P B later) + 1

/-- The mean number of batches is at most a geometric series. -/
theorem Protocol.ex_attempts {f : ℝ} (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ f) (hf : f < 1) {ls : List (Fin 8)}
    (distinct : ls.Nodup) : ((P.batch.iid (Fin 8)).ex fun B => P.attempts B ls) ≤ 1 / (1 - f) := by
  have pos : 0 < 1 - f := by linarith
  induction ls with
  | nil => exact Law.ex_le_const _ fun _ => Nat.cast_zero.trans_le (by positivity)
  | cons l ls ih =>
    rw [List.nodup_cons] at distinct
    obtain ⟨new, distinct⟩ := distinct
    have later (B b) : P.attempts (update B l b) ls = P.attempts B ls := by
      clear ih distinct
      induction ls with
      | nil => rfl
      | cons l' ls ih =>
        rw [List.mem_cons, not_or] at new
        simp only [attempts, update_of_ne (Ne.symm new.1), ih new.2]
    have f0 := (Law.pr_nonneg _ _).trans fails
    rw [Law.pr_not] at fails
    calc _ ≤ (P.batch.iid (Fin 8)).ex fun B => f * P.attempts B ls + 1 := by
          refine (Law.ex_pi_update _ l _).trans_le (Law.ex_mono _ fun B => ?_)
          simp only [attempts, update_self, later, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Law.ex_add,
            Law.ex_const, Law.ex_ite]
          linarith [mul_le_mul_of_nonneg_right fails (Nat.cast_nonneg (α := ℝ) (P.attempts B ls))]
      _ ≤ f * (1 / (1 - f)) + 1 := by
          rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (ih distinct) f0) le_rfl
      _ = _ := by field_simp; ring

namespace Implementation
variable (I : Implementation P)

theorem length_records_le {o : Fin 8 → Outcome P I.length} {B : Fin 8 → Batch P.Messages P.runs}
    (coupled : ∀ l B', o l = .completed B' → B l = B') (H : Hash) (salt : Fin 8 → Salt) (ls : List (Fin 8)) :
    (I.derive H o salt ls).records.length ≤ P.attempts B ls := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [derive, Protocol.attempts]
    cases outcome : o l with
    | stopped sent => exact Nat.le_add_left 1 _
    | completed B' =>
      obtain rfl := coupled l B' outcome
      dsimp only
      split
      next bad =>
        rw [ite_eq_right fun a : P.Accepts (B l) => by have := a.1; have := a.2.1; omega]
        exact Nat.succ_le_succ ih
      split
      · exact Nat.le_add_left 1 _
      next missed =>
        rw [ite_eq_right fun a : P.Accepts (B l) => missed ⟨(B l).bobString, ⟨fun i hi => (Bool.and_eq_true_iff.1 hi).1, a.2.2⟩, rfl⟩]
        exact Nat.succ_le_succ ih

theorem length_records_le_length (H : Hash) (o : Fin 8 → Outcome P I.length) (salt : Fin 8 → Salt) (ls : List (Fin 8)) :
    (I.derive H o salt ls).records.length ≤ ls.length := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [derive]
    cases o l <;> dsimp only <;> (try split_ifs) <;> simp [ih]

/-- Salt, tag and confirmation take 770 bits. One more pays for the program's bias. -/
theorem meanBytes_le (admissible : I.Admissible) {f : ℝ} (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ f) (hf : f < 1) :
    I.meanBytes ≤ (I.length + 771) / 8 / (1 - f) := by
  obtain ⟨joint, played, ideal, agree, -⟩ := admissible.faithful
  have size : len I.Record = I.length + 770 :=
    (rfl : _ = len ((Fin I.length → Bool) × Bool × Salt × Tag × Bool × Tag)).trans (by simp [len_prod, len_fun])
  let count (s : I.Play) : ℝ := (unif Hash).ex fun H => (I.derive H s.1 s.2 (List.finRange 8)).records.length
  have exact : ((joint.map Prod.fst).prod (unif _)).ex count ≤ 1 / (1 - f) := by
    refine le_trans ?_ (Protocol.ex_attempts fails hf (List.nodup_finRange 8))
    rw [Law.ex_prod, ← ideal, Law.ex_map, Law.ex_map]
    exact Law.ex_mono_support _ fun x hx => Law.ex_le_const _ fun salt =>
      Law.ex_le_const _ fun H => Nat.cast_le.2 (I.length_records_le (agree x hx) H salt _)
  have biased := (abs_le.1 (played.abs_ex_sub_le_mul (φ := count) (l := 0) (u := 8) (fun _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)
    fun s => Law.ex_le_const _ fun H => by exact_mod_cast I.length_records_le_length H s.1 s.2 (List.finRange 8))).2
  have short : (I.length : ℝ) ≤ 2 ^ 60 := by exact_mod_cast admissible.short
  have once : 1 ≤ 1 / (1 - f) := (one_le_div (by linarith)).2 (by linarith [(Law.pr_nonneg _ _).trans fails])
  have batches : (I.randomSession.ex fun R => R.records.length) ≤ 1 / (1 - f) + 8 / 2 ^ 256 := by
    rw [randomSession_eq, Law.ex_bind]
    show (law I.play).ex count ≤ _
    linarith only [exact, biased]
  rw [meanBytes, Law.ex_div_const, Law.ex_mul_const, size, div_eq_mul_one_div _ (1 - f)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right batches (by positivity : (0 : ℝ) ≤ I.length + 770)]

end Implementation
end EKEX
