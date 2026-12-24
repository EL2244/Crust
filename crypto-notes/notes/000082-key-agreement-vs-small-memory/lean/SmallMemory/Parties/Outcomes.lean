import SmallMemory.Parties.Correctness
import Shared.Probability.Part

/-!
# The dialogue has the outcomes of the construction

Each word is a fixed piece of the construction's transcript, and every piece is some word. The keys are the construction's, and the
seed and Alice's choices are uniform.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography
variable {n h : ℕ}

/-! ## Writing out a transcript -/

open Classical in
def rowAt (τ : Transcript n h) (t v i : ℕ) : Output n :=
  if hv : IsVertex n h t v then τ.tables ⟨t, Nat.lt_succ_of_le hv.1⟩ ⟨v, hv.2⟩ i else 0

open Classical in
def offsetsAt (τ : Transcript n h) : (t v : ℕ) → Fin 4 → ZMod (size n h t)
  | 0, _ => 0
  | t + 1, v => if hv : IsVertex n h (t + 1) v then τ.offsets ⟨t, hv.1⟩ ⟨v, hv.2⟩ else 0

/-- The piece of the transcript that is sent in round `r`. -/
def Timetable.piece (O : Timetable) (τ : Transcript n h) (r : ℕ) : Message n :=
  let p := job n r
  (if O.Does .table p ∧ position n r < size n h (O.level p) then rowAt τ (O.level p) (O.vertex p) (position n r) else 0,
    if O.Does .ready p then fun ℓ => bin _ (offsetsAt τ (O.level p) (O.vertex p) ℓ).val else 0,
    if p = O.length then fun v => bin _ (τ.names v).val else 0)

def Timetable.write (O : Timetable) (τ : Transcript n h) : List (Message n) := (List.range (round n O.length 1)).map (O.piece τ)

theorem Order.write_injective (O : Order n h) : Function.Injective (O.write : Transcript n h → _) := by
  intro τ τ' same
  have piece {r} (lt : r < round n O.length 1) : O.piece τ r = O.piece τ' r := List.map_inj_left.1 same r (List.mem_range.2 lt)
  have inside (κ) {t v i} (hv : IsVertex n h t v) (hi : i < 2 ^ (n + 1)) : round n (O.time κ t v) i < round n O.length 1 :=
    block_lt (O.time_lt hv) hi
  have name {t} (ht : t ≤ h + 1) {a b : ZMod (size n h t)} (eq : bin (n + 1) a.val = bin (n + 1) b.val) : a = b := by
    rw [← cast_num_bin ht a, eq, cast_num_bin ht]
  have start := Nat.two_pow_pos (n + 1)
  obtain ⟨offsets, tables, names⟩ := τ
  obtain ⟨offsets', tables', names'⟩ := τ'
  congr
  · funext t v ℓ
    have hv : IsVertex n h (t + 1) v := ⟨t.2, v.2⟩
    have := congrArg (·.2.1 ℓ) (piece (inside .ready hv start))
    obtain ⟨-, level, vertex⟩ := O.at_time (κ := .ready) hv
    simp only [Timetable.piece] at this
    rw [job_round start, ite_eq_left (O.does_time hv), ite_eq_left (O.does_time hv), level, vertex] at this
    exact name (by omega) (by simpa [offsetsAt, hv] using this)
  · funext t v i
    have hv : IsVertex n h t v := ⟨Nat.le_of_lt_succ t.2, v.2⟩
    have hi := val_lt_two_pow t.2.le i
    have := congrArg (·.1) (piece (inside .table hv hi))
    simp only [Timetable.piece, job_round hi, position_round hi, O.at_time hv] at this
    simpa [O.does_time hv, i.val_lt, rowAt, hv] using this
  · funext v
    refine name le_rfl ?_
    simpa [Timetable.piece, job_round start] using congrArg (·.2.2 v) (piece (r := round n O.length 0) (Nat.lt_succ_self _))

/-! ## One run -/

namespace Run
variable {O : Order n h} (R : Run O)

theorem word_eq (r : ℕ) : R.word r = O.piece (outcome R.hash R.secrets R.choices).transcript r := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Timetable.piece]
  · by_cases does : O.Does .table (job n r)
    · obtain ⟨t, v, hv, now⟩ := O.eq_time does.1 does.2
      simp only [(R.prepared hv).table_sent hv now, now, O.at_time hv]
      simp [O.does_time hv, rowAt, hv, outcome]
    · simp only [word, Dialogue.speak, apply_ite Prod.fst, does, false_and, ite_false, ite_self]
  · by_cases does : O.Does .ready (job n r)
    · obtain ⟨t, v, hv, now⟩ := O.eq_time does.1 does.2
      obtain ⟨-, level, vertex⟩ := O.at_time (κ := .ready) hv
      rw [(R.prepared hv).sends r now, ite_eq_left does, now, level, vertex]
      cases t <;> simp [offsetsAt, hv, outcome, offsets]
    · simp only [word, Dialogue.speak, apply_ite Prod.snd, apply_ite Prod.fst, does, false_and, ite_false, ite_self]
  · by_cases done : job n r = O.length
    · simp [word, Dialogue.speak, done, O.alice_last, R.holds_top done, content, Secrets.content, outcome, held_eq _ _ _ le_rfl,
        aliceName]
    · simp only [word, Dialogue.speak, apply_ite Prod.snd, done, ite_false, ite_self]

theorem outcome_eq : (dialogue n h O.toTimetable).outcome R.hash R.coins =
    let o := outcome R.hash R.secrets R.choices
    ⟨O.write o.transcript, o.aliceKey, o.bobKey⟩ := by
  have last : job n (round n O.length 0) = O.length := job_round (Nat.two_pow_pos _)
  have done : job n (round n O.length 1) = O.length := job_round (Nat.one_lt_two_pow n.succ_ne_zero)
  have names : (R.his (round n O.length 1)).2.2 = (R.word (round n O.length 0)).2.2 := rfl
  refine (Outcome.mk.injEq ..).mpr ⟨List.map_congr_left fun r _ => R.word_eq r, ?_, ?_⟩
  · change (alice n h O.toTimetable).think R.hash _ (R.hers _) = _
    simp [done, R.holds_top done, content, Secrets.content, outcome, held_eq _ _ _ le_rfl, aliceName]
  · change (bob n h O.toTimetable).think R.hash _ (R.his _) = _
    simp [done, last, names, R.word_eq, R.his_seed (r := round n O.length 1) (Nat.succ_pos _), Timetable.piece,
      cast_num_bin le_rfl, outcome, secrets]

end Run

/-! ## All runs -/

/-- The seed and the choices are made from different coins, so they are uniform and independent. -/
theorem law_seed_choices (O : Order n h) (H : Hash n) :
    (law fun coins => ((⟨H, coins⟩ : Run O).seed, (⟨H, coins⟩ : Run O).choices)) = unif (Word n × Choices n h) := by
  have distinct : Function.Injective O.choosing := fun u v same => Fin.ext <| by
    simpa [Order.choosing, job_round (Nat.two_pow_pos _), O.at_time ⟨h.zero_le, u.2⟩, O.at_time ⟨h.zero_le, v.2⟩] using
      congrArg (fun r : Fin _ => O.vertex (job n r)) same
  have row : (law fun s : Str n => (num s : ZMod (size n h 0))) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun a => bin n a.val, fun s => by simp [bin_mod],
      fun a => by simp [num_bin (a.val_lt.trans_eq size_zero)]⟩)
  have rows : (law fun (c : Fin (round n O.length 1) → Str n) v => (num (c (O.choosing v)) : ZMod (size n h 0))) = unif _ := by
    rw [law_comp (law_restrict distinct) fun (c : _ → Str n) v => (num (c v) : ZMod (size n h 0)),
      law_pi_eq_pi fun _ (s : Str n) => (num s : ZMod (size n h 0)), row, unif_fun]
  rw [← unif_prod_unif, ← rows, ← law_apply (K := fun _ => Word n) (⟨0, Nat.succ_pos _⟩ : Fin (round n O.length 1)), ← law_pair]
  exact (law_equiv (Ω := (dialogue n h O.toTimetable).Coins) (Ω' := (Fin _ → Word n) × (Fin _ → Str n))
    ((Equiv.prodComm _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm) _).symm

/-- **In every order, Alice and Bob carry out Construction 4.2.** -/
theorem run_dialogue (O : Order n h) (H : Hash n) :
    (dialogue n h O.toTimetable).run H = (construction n h H).map fun o => ⟨O.write o.transcript, o.aliceKey, o.bobKey⟩ := by
  have : construction n h H = law fun p : Word n × Choices n h => outcome H (.ofSeed H p.1) p.2 := by rw [law_prod]; rfl
  rw [this, ← law_comp (law_seed_choices O H)]
  exact law_congr fun coins => Run.outcome_eq ⟨H, coins⟩

end SmallMemory.Parties
