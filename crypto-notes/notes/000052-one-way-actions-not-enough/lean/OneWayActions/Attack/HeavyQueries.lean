import OneWayActions.Attack.Intersections
import OneWayActions.Attack.Learning

/-!
# With a table of random strings, every protocol is broken

This is Lemma 5.4. After each message Eve makes the heavy queries, until her view is light (`Learning`). Then an execution
rarely clashes with a twin (`Executions`), so that one party can be exchanged between the two (`Exchange`). It follows that
she misses no intersection query, and that Alice's key in a twin is a good guess (`Intersections`).

The paper follows Barak and Mahmoody, and gets a quadratic number of queries. Any polynomial will do, and we spend that
freedom on a shorter proof. So our form of the lemma is weaker than the printed one, and its algorithm is not quite the same.

* It makes `(500 * (q + 2)) ^ 14` lookups, and `δ` is fixed at 1/100, the only value that the paper uses.
* Eve learns after each message and not after each query, and she has a different test for a heavy query (see `Learning`).
* She outputs Alice's key in a twin, and not the likelier value of Bob's key.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical

variable {I C : Type} [Entries I] [Finite C] [Nonempty C]

namespace Attack.Target
variable (T : Target I C)

/-- After each message, `N` further lookups make clashes so rare that the next move breaks `Good` with probability at most
`δ`. -/
def Learnable (N : ℕ) (δ : ℝ) : Prop :=
  ∀ t ≤ T.protocol.messages, ∀ eve : Spy I, eve.AtMost (t * N) →
    ∃ eve' : Spy I, eve'.AtMost ((t + 1) * N) ∧ T.Improves t eve' eve ∧ 3 * T.clashRate (T.view t eve') ≤ δ ^ 2

/-- The key of the party `p`. -/
def key (p : Party) (x : Execution I C) : Bool :=
  (T.protocol.key p (x.coins p) (T.messages T.protocol.messages x)).run x.table.reply

variable {T} {N : ℕ} {δ : ℝ}

/-- The choice of parameters, in terms of one large number `b`. -/
theorem learnable {b : ℕ} (large : 15 ≤ b) (short : T.protocol.messages < b) (few : T.AtMost (b ^ 2))
    (sparse : density T.drawn ≤ 1 / b ^ 14) : T.Learnable (b ^ 8) (1 / b) := by
  intro t le eve cheap
  have large' : (15 : ℝ) ≤ b := by exact_mod_cast large
  have enough : ((b ^ 2 : ℕ) : ℝ) < (b ^ 8 : ℕ) * (1 / b ^ 5) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity), Nat.cast_pow, Nat.cast_pow, ← pow_add]
    exact pow_lt_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨eve', cheap', improves, light⟩ := exists_light le few enough cheap
  refine ⟨eve', Nat.succ_mul _ _ ▸ cheap', improves, ?_⟩
  have total : 1 + (b ^ 2 + (t * b ^ 8 + b ^ 8 + 1)) ≤ 4 * b ^ 9 := by
    have : (t + 1) * b ^ 8 ≤ b * b ^ 8 := Nat.mul_le_mul_right _ (by omega)
    have : b ^ 2 ≤ b ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : 1 ≤ b ^ 9 := Nat.one_le_pow _ _ (by omega)
    linarith
  have nonneg := density_nonneg T.drawn
  calc 3 * T.clashRate (T.view t eve')
      ≤ 3 * (b ^ 2 * (1 / b ^ 5 + (1 + (b ^ 2 + (t * b ^ 8 + b ^ 8 + 1)) : ℕ) * density T.drawn)) :=
        mul_le_mul_of_nonneg_left ((light.clashRate_le few).trans_eq (by push_cast; ring)) (by norm_num)
    _ ≤ 3 * (b ^ 2 * (1 / b ^ 5 + (4 * b ^ 9 : ℕ) * (1 / b ^ 14))) := by gcongr
    _ = 15 / b ^ 3 := by push_cast; field_simp; ring
    _ ≤ b / b ^ 3 := by gcongr
    _ = (1 / b) ^ 2 := by field_simp

/-- Eve keeps up with the messages: after `t` of them, she has missed an intersection with probability at most `t * δ`. -/
theorem Learnable.exists_good (learnable : T.Learnable N δ) (nonneg : 0 ≤ δ) {t : ℕ} (le : t ≤ T.protocol.messages) :
    ∃ eve : Spy I, eve.AtMost ((t + 1) * N) ∧ 3 * T.clashRate (T.view t eve) ≤ δ ^ 2 ∧
      T.executions.pr (¬(stage le eve).Good ·) ≤ t * δ := by
  induction t with
  | zero =>
    obtain ⟨eve, cheap, -, rare⟩ := learnable 0 le (fun _ => .ret ()) fun _ => QueryAlg.atMost_ret _
    exact ⟨eve, cheap, rare, by simp [Stage.Good, stage, asked]⟩
  | succ t ih =>
    obtain ⟨eve, cheap, rare, good⟩ := ih (t.le_succ.trans le)
    -- The speaker computes the message. Then Eve sees it, and goes on learning.
    let speak : (stage (t.le_succ.trans le) eve).Move (speaker t) :=
      ⟨fun v c => T.protocol.say c v.1, fun _ => say_subset le⟩
    obtain ⟨eve', cheap', improves, rare'⟩ := learnable (t + 1) le (fun m => eve (m.take t)) fun _ => cheap _
    have stays (x : Execution I C) (good : speak.after.Good x) : (stage le eve').Good x := by
      refine good.mono (fun _ => rfl) fun y same => ?_
      obtain ⟨messages, replies⟩ := view_eq_iff.1 (improves x y same)
      exact view_eq_iff.2 ⟨messages_eq_of_succ messages, by simpa only [take_messages t.le_succ] using replies⟩
    refine ⟨eve', cheap', rare', ?_⟩
    calc T.executions.pr (¬(stage le eve').Good ·)
        ≤ T.executions.pr (¬speak.after.Good ·) := Law.pr_mono _ fun x => mt (stays x)
      _ ≤ t * δ + δ := (speak.pr_not_good_le nonneg rare).trans (add_le_add good le_rfl)
      _ = (t + 1 : ℕ) * δ := by push_cast; ring

/-- The parties compute their keys, still without an intersection that Eve misses, and she guesses. -/
theorem Learnable.exists_eavesdropper (learnable : T.Learnable N δ) (nonneg : 0 ≤ δ) :
    ∃ eve : List Bool → TableAlg I Bool, (∀ m, (eve m).AtMost ((T.protocol.messages + 1) * N)) ∧
      (T.executions.pr fun x => (eve (T.messages T.protocol.messages x)).run x.table.reply ≠ T.key bob x) ≤
        (T.executions.pr fun x => T.key alice x ≠ T.key bob x) + (δ ^ 2 + 2 * ((T.protocol.messages + 2) * δ)) := by
  obtain ⟨eve, cheap, rare, good⟩ := learnable.exists_good nonneg le_rfl
  have sub (p : Party) (x : Execution I C) :
      (T.protocol.key p (x.coins p) (T.messages T.protocol.messages x)).asked x.table.reply ⊆ T.lookups x := by
    intro a mem
    cases p <;> simp [lookups_eq, mem]
  let first : (stage (T := T) le_rfl eve).Move alice := ⟨fun v c => T.protocol.key alice c v.1, sub alice⟩
  let second : first.after.Move bob := ⟨fun v c => T.protocol.key bob c v.1, sub bob⟩
  obtain ⟨guess, right⟩ := second.after.exists_guess T.key fun {p x y} same replays => by
    rw [key, key, replays.coins, (view_eq_iff.1 same).1]
    refine QueryAlg.run_congr fun a mem => replays.reply a ?_
    cases p
    exacts [List.mem_append_left _ (List.mem_append_right _ mem), List.mem_append_right _ mem]
  refine ⟨fun m => (eve m).withTrace.map fun r => guess (m, r.2), fun m => (cheap m).withTrace.map _, ?_⟩
  simp only [QueryAlg.run_map, QueryAlg.run_withTrace]
  refine right.trans (add_le_add le_rfl ?_)
  have clash : 3 * T.clashRate second.after.view ≤ δ ^ 2 := rare
  linarith [first.pr_not_good_le nonneg rare, second.pr_not_good_le nonneg rare, sq_nonneg δ]

end Attack.Target

/-- The number of lookups in the attack. Only the fact that it is a polynomial matters. -/
def attackCost (q : ℕ) : ℕ := (500 * (q + 2)) ^ 14

/-- **Lemma 5.4**, the attack of Impagliazzo and Rudich, for a table whose encodings are sparse and can be inverted. If
a protocol has at most `q` messages and `q` lookups for each, then Eve misses Bob's key hardly more often than Alice does.
The number of her lookups does not depend on the size of the table. -/
theorem exists_attack (U : Finset I) (F₀ : Table I) {P : QueryProtocol (Lookup I) (I → Option (List Bool)) C} {q : ℕ}
    (small : P.Within (fun _ => 1) q) (sparse : attackCost q * density U ≤ 1) :
    ∃ eve : List Bool → TableAlg I Bool, (∀ t, (eve t).AtMost (attackCost q)) ∧
      ((redraw U F₀).ex fun F => (P.outcome F.reply).pr fun o => (eve o.transcript).run F.reply ≠ o.key bob) ≤
        ((redraw U F₀).ex fun F => P.error F.reply) + 1 / 100 := by
  let T : Attack.Target I C := ⟨P, U, F₀⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 500 * (q + 2) := ⟨_, rfl⟩
  have short : 500 * (P.messages + 2) ≤ b := by have := small.messages; omega
  have large : (1000 : ℝ) ≤ b := by exact_mod_cast (by omega : 1000 ≤ b)
  rw [attackCost, ← hb] at sparse ⊢
  have learnable : T.Learnable (b ^ 8) (1 / b) := by
    refine Attack.Target.learnable (by omega) (by change P.messages < b; omega) (fun x => ?_) ?_
    · exact ((QueryAlg.atMost_iff_costsAtMost.2 (small.play x.coins)).length_le _).trans
        (sq b ▸ Nat.mul_le_mul (by omega) (by omega))
    · rwa [le_div_iff₀ (by positivity), mul_comm, ← Nat.cast_pow]
  obtain ⟨eve, cheap, right⟩ := learnable.exists_eavesdropper (by positivity)
  refine ⟨eve, fun m => (cheap m).mono ?_, ?_⟩
  · calc (P.messages + 1) * b ^ 8 ≤ b * b ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ b ^ 14 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have loss : (1 / b : ℝ) ^ 2 + 2 * ((P.messages + 2) * (1 / b)) ≤ 1 / 100 := by
    have first : (1 / b : ℝ) ^ 2 ≤ (1 / 1000) ^ 2 := by gcongr
    have second : (P.messages + 2) * (1 / b : ℝ) ≤ 1 / 500 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm, one_mul]
      exact_mod_cast short
    linarith
  simpa [T, Attack.Target.executions, Attack.Target.key, Attack.Target.messages, Law.pr_prod, QueryProtocol.error,
    QueryProtocol.outcome, QueryProtocol.play] using right.trans (add_le_add le_rfl loss)

end OneWayActions
