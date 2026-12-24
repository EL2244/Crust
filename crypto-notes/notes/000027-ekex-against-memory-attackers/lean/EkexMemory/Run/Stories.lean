import EkexMemory.Definitions.Run
import EkexMemory.Dialogue.Script
import EKEX.Basic

/-! # Every story leaves the same trace

A *story* consists of the parties' secrets. Its *trace* lists the values of the forms in all commitments, answers and cosets.
Whatever the parties' bits are, any trace can be explained by suitable coins, and the trace is linear in the coins. So its law does
not depend on the bits. -/

noncomputable section
namespace EkexMemory
open Complexity Matrix EKEX

/-- The values of the eight forms. -/
abbrev Values : Type := Fin 8 → 𝔽

/-- The uniform numbers among Alice's secrets and among Bob's. -/
abbrev StoryCoins (last : ℕ) : Type := ((Fin (last + 1) → Values) × Values × Values) × (Fin 8 → Fin (last + 2) → 𝔽)

/-- The secrets of a run: Alice's bit, Bob's eight bits, and their uniform numbers. -/
structure Story (last : ℕ) : Type where
  a : Bool
  b : Fin 8 → Bool
  coins : StoryCoins last

/-- The values in Bob's last answer, the values in the two cosets, and the numbers y₀ that his samples encrypt. -/
abbrev Closing : Type := Values × (Bool → Values) × Values

/-- The values in the commitment of each round and in the answer to it, and the closing values. -/
abbrev Trace (last : ℕ) : Type := (Fin (last + 1) → Values × Values) × Closing

variable {last : ℕ}

instance : Bits (Story last) := writtenAs fun s => (s.a, s.b, s.coins)

theorem form_cases (last : ℕ) (i : Fin 8) :
    i < 4 ∧ form (last + 1) i = ⟨last, false⟩ ∨ ¬i < 4 ∧ form (last + 1) i = ⟨last + 1, true⟩ := by
  by_cases h : i < 4
  exacts [.inl ⟨h, ite_eq_left h⟩, .inr ⟨h, ite_eq_right h⟩]

theorem form_time (last : ℕ) (i : Fin 8) : last ≤ (form (last + 1) i).T ∧ (form (last + 1) i).T ≤ last + 1 := by
  obtain ⟨-, e⟩ | ⟨-, e⟩ := form_cases last i <;> simp [e]

theorem val_ofNat_of_le {n t : ℕ} (le : t ≤ n) : (Fin.ofNat (n + 1) t).val = t := Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)

/-- Alice relays in round `r` when she has the bit `a`. -/
abbrev Relays (last : ℕ) (a : Bool) (r : ℕ) : Prop := (last - r).bodd ≠ a

theorem Relays.alternates {a : Bool} {r : ℕ} (h : Relays last a (r + 1)) (lt : r < last) : ¬Relays last a r := by
  simp [Relays, show last - r = last - (r + 1) + 1 by omega, Bool.eq_not_of_ne h]

namespace Story
variable (s : Story last)

def alice : AliceSecrets last := ⟨s.a, s.coins.1.1, s.coins.1.2.1, s.coins.1.2.2⟩

def bob : BobSecrets last := fun i => (s.b i, s.coins.2 i)

/-- The values that Alice draws for round `r`. -/
def drawn (r : ℕ) : Values := s.coins.1.1 (Fin.ofNat _ r)

/-- Bob's answer to the value `x` of form `i` at the time `t`. -/
def answer (i : Fin 8) (t : ℕ) (x : 𝔽) : 𝔽 := (if t.bodd = s.b i then x else -x) + s.coins.2 i (Fin.ofNat _ t)

/-- What Bob does to the values in round `r`. -/
def change (r : ℕ) (x : Values) : Values := fun i =>
  if (form (last + 1) i).T - r = 0 then x i else s.answer i ((form (last + 1) i).T - r) (x i)

/-- The values in the commitment of round `r`, unless it is blank. -/
def held (r : ℕ) : Values := if Relays last s.a r then s.change (r - 1) (s.drawn (r - 1)) + s.drawn r else s.drawn r

/-- The same, with the values `first` for a blank commitment. -/
def shown (first : Values) (r : ℕ) : Values := if r = 0 ∧ Relays last s.a r then first else s.held r

/-- The values in coset number `k`. -/
def inCoset (k : Bool) : Values := if k = s.a then s.coins.1.2.2 else s.change last (s.held last) + s.coins.1.2.1

def closing : Closing := (s.change last (s.held last), s.inCoset, fun i => s.answer i 0 (s.inCoset (form (last + 1) i).j i))

def trace (first : Values) : Trace last := (fun r => (s.shown first r, s.change r (s.shown first r)), s.closing)

/-- The trace is linear in the coins. -/
def traceHom (last : ℕ) (a : Bool) (b : Fin 8 → Bool) : StoryCoins last × Values →+ Trace last :=
  .mk' (fun c => trace ⟨a, b, c.1⟩ c.2) fun ⟨c, f⟩ ⟨c', f'⟩ => by
    have answers (i t x x') : answer ⟨a, b, c + c'⟩ i t (x + x') = answer ⟨a, b, c⟩ i t x + answer ⟨a, b, c'⟩ i t x' := by
      simp only [answer, Prod.snd_add, Pi.add_apply]; split <;> ring
    have changes (r x x') : change ⟨a, b, c + c'⟩ r (x + x') = change ⟨a, b, c⟩ r x + change ⟨a, b, c'⟩ r x' := by
      funext i; simp only [change, Pi.add_apply, answers]; split <;> rfl
    have draws (r) : drawn ⟨a, b, c + c'⟩ r = drawn ⟨a, b, c⟩ r + drawn ⟨a, b, c'⟩ r := rfl
    have holds (r) : held ⟨a, b, c + c'⟩ r = held ⟨a, b, c⟩ r + held ⟨a, b, c'⟩ r := by
      simp only [held, draws, changes]; split
      exacts [add_add_add_comm .., rfl]
    have shows (r) : shown ⟨a, b, c + c'⟩ (f + f') r = shown ⟨a, b, c⟩ f r + shown ⟨a, b, c'⟩ f' r := by
      simp only [shown, holds]; split <;> rfl
    have cosets : inCoset ⟨a, b, c + c'⟩ = inCoset ⟨a, b, c⟩ + inCoset ⟨a, b, c'⟩ := by
      funext k; simp only [inCoset, holds, changes, Pi.add_apply]; split
      exacts [rfl, add_add_add_comm ..]
    simp only [trace, closing, Prod.mk_add_mk, shows, holds, cosets, changes, Pi.add_apply, answers]
    rfl

/-- Coins that give the trace of `s` when the parties have the bits `a` and `b`. -/
def retold (first : Values) (a : Bool) (b : Fin 8 → Bool) : Story last :=
  let x := s.shown first
  let before (i : Fin 8) (t : ℕ) := if t = 0 then s.inCoset (form (last + 1) i).j i else x ((form (last + 1) i).T - t) i
  ⟨a, b, (fun r => if Relays last a r then x r - s.change (r.val - 1) (x (r.val - 1)) else x r,
      s.inCoset (!a) - s.change last (s.held last), s.inCoset a),
    fun i t => s.answer i t (before i t) - if t.val.bodd = b i then before i t else -before i t⟩

theorem shown_of_pos (first : Values) {r : ℕ} (pos : 0 < r) : s.shown first r = s.held r := ite_eq_right fun h => pos.ne' h.1

theorem trace_retold (pos : 0 < last) (first a b) : (s.retold first a b).trace (s.shown first 0) = s.trace first := by
  have changes {r} (le : r ≤ last) : (s.retold first a b).change r (s.shown first r) = s.change r (s.shown first r) := by
    funext i
    have := form_time last i
    refine if_ctx_congr Iff.rfl (fun _ => rfl) fun h => ?_
    rw [answer]
    simp only [retold, val_ofNat_of_le (show (form (last + 1) i).T - r ≤ last + 1 by omega), ite_eq_right h,
      Nat.sub_sub_self (le.trans this.1), add_sub_cancel]
  have draws {r} (le : r ≤ last) : (s.retold first a b).drawn r =
      if Relays last a r then s.shown first r - s.change (r - 1) (s.shown first (r - 1)) else s.shown first r := by
    simp only [drawn, retold, val_ofNat_of_le le]
  have shows {r} (le : r ≤ last) : (s.retold first a b).shown (s.shown first 0) r = s.shown first r := by
    rw [shown, held, draws le, show (s.retold first a b).a = a from rfl]
    by_cases h : Relays last a r
    · obtain _ | r := r
      · exact ite_eq_left ⟨rfl, h⟩
      rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h, Nat.add_sub_cancel, draws (Nat.le_of_lt le), ite_eq_right (h.alternates le),
        changes (Nat.le_of_lt le), add_sub_cancel]
    · rw [ite_eq_right (h ·.2), ite_eq_right h, ite_eq_right h]
  have answered : (s.retold first a b).change last ((s.retold first a b).held last) = s.change last (s.held last) := by
    rw [← shown_of_pos _ (s.shown first 0) pos, shows le_rfl, changes le_rfl, shown_of_pos _ _ pos]
  have cosets : (s.retold first a b).inCoset = s.inCoset := by
    funext k
    rw [inCoset, answered]
    cases k <;> cases a <;> simp [retold]
  refine Prod.ext (funext fun r => ?_) (Prod.ext answered (Prod.ext cosets (funext fun i => ?_)))
  · simp only [trace, shows r.is_le, changes r.is_le]
  · simp only [trace, closing, cosets]
    rw [answer]
    simp only [retold, val_ofNat_of_le (Nat.zero_le _), ite_true, add_sub_cancel]

/-- **The law of the trace does not depend on the parties' bits.** -/
theorem law_trace (pos : 0 < last) (a b a' b') : law (traceHom last a b) = law (traceHom last a' b') := by
  have le (a b a' b') : (traceHom last a b).range ≤ (traceHom last a' b').range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨((retold ⟨a, b, c.1⟩ c.2 a' b').coins, _), trace_retold ⟨a, b, c.1⟩ pos c.2 a' b'⟩
  exact law_eq_of_range_eq _ _ (le_antisymm (le ..) (le ..))

end Story

/-- The numbers xₜ and yₜ of the dialogues, read off from a trace. -/
def Trace.numbers (τ : Trace last) (i : Fin 8) : Numbers 𝔽 :=
  let T := (form (last + 1) i).T
  (fun t => if t ≤ T then if t = 0 then τ.2.2.1 (form (last + 1) i).j i else (τ.1 (Fin.ofNat _ (T - t))).1 i else 0,
    fun t => if t ≤ T then if t = 0 then τ.2.2.2 i else (τ.1 (Fin.ofNat _ (T - t))).2 i else 0)

/-- The dialogues depend on the parties' numbers only through the trace. -/
theorem Story.numbers_eq (s : Story last) (pos : 0 < last) (decoded) (first : Values) (i : Fin 8) :
    (form (last + 1) i).numbers s.a (s.alice.knows decoded i).drew (s.bob.knows i) (first i) = (s.trace first).numbers i := by
  have time := form_time last i
  have drew (t) : (s.alice.knows decoded i).drew (t + 1) = s.drawn ((form (last + 1) i).T - (t + 1)) i := rfl
  have answers : (s.bob.knows i).answer = s.answer i := rfl
  have zero : (form (last + 1) i).value s.a (s.alice.knows decoded i).drew (s.bob.knows i) 0 = s.inCoset (form (last + 1) i).j i := by
    have top : s.coins.1.1 (.last last) = s.drawn last := congrArg _ (Fin.ext (val_ofNat_of_le le_rfl).symm)
    rw [Form.value, drew, answers]
    obtain ⟨h, e⟩ | ⟨h, e⟩ := form_cases last i <;> cases ha : s.a <;>
      simp [AliceSecrets.knows, alice, inCoset, held, change, Relays, e, h, ha, top, Nat.sub_sub_self pos, add_comm, add_left_comm, add_assoc]
  have later {t} (lt : t < (form (last + 1) i).T) : (if t + 1 = (form (last + 1) i).T ∧ (t + 1).bodd ≠ (s.a ^^ (form (last + 1) i).j)
      then first i else (form (last + 1) i).value s.a (s.alice.knows decoded i).drew (s.bob.knows i) (t + 1)) =
        s.shown first ((form (last + 1) i).T - (t + 1)) i := by
    have relays : Relays last s.a ((form (last + 1) i).T - (t + 1)) ↔ (t + 1).bodd ≠ (s.a ^^ (form (last + 1) i).j) := by
      obtain ⟨-, e⟩ | ⟨-, e⟩ := form_cases last i <;> simp only [e, Relays] at lt ⊢
      · rw [Nat.sub_sub_self lt, Bool.xor_false]
      · rw [show last - (last + 1 - (t + 1)) = t by omega]; simp
    rw [shown, held, Form.value, drew, drew, answers]
    by_cases h : (t + 1).bodd = (s.a ^^ (form (last + 1) i).j)
    · rw [ite_eq_right (·.2 h), ite_eq_left h, ite_eq_right (relays.1 ·.2 h), ite_eq_right (relays.1 · h)]
    by_cases top : t + 1 = (form (last + 1) i).T
    · rw [ite_eq_left ⟨top, h⟩, ite_eq_left ⟨by omega, relays.2 h⟩]
    rw [ite_eq_right (top ·.1), ite_eq_right h, ite_eq_right fun e => by omega, ite_eq_left (relays.2 h), Pi.add_apply, change, Nat.sub_sub,
      Nat.sub_sub_self (by omega), ite_eq_right (by omega)]
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;> refine if_ctx_congr Iff.rfl (fun le => ?_) fun _ => rfl
  all_goals
    obtain _ | t := t
    · simp only [show 0 ≠ (form (last + 1) i).T by omega, false_and, ite_false, ite_true, zero, trace, closing, answers]
    · simp only [later le, trace, val_ofNat_of_le (show (form (last + 1) i).T - (t + 1) ≤ last by omega), change,
        Nat.sub_sub_self le, Nat.succ_ne_zero, ite_false, answers]

/-! ## The stories of agreeing runs -/

/-- The dialogues of a story, if Alice decodes the vector `decoded`. -/
def Story.talk (s : Story last) (S : Strategy 8) (decoded : Fin 4 → 𝔽) : Law (Spoken last × Option Bool) :=
  (shortMessages S (last + 1) s.a (s.alice.knows decoded) s.bob.knows).map fun d => (inSlots last d.1, d.2)

/-- The vector that she ought to decode. -/
def Story.plain (s : Story last) : Fin 4 → 𝔽 := block s.a s.closing.2.2

theorem Story.right (s : Story last) (i : Fin 8) : (s.alice.knows s.plain i).Right (form (last + 1) i) s.a (s.bob.knows i) := by
  intro h
  have entry (v : Values) : block (form (last + 1) i).j v (Fin.ofNat 4 i) = v i := by fin_cases i <;> rfl
  simp only [AliceSecrets.knows, plain, alice, h, entry, closing, inCoset, ite_true]
  rfl

/-- A story for Alice's bit `a`. -/
def stories (last : ℕ) (a : Bool) : Law (Story last) := (unif _).bind fun b => law fun coins => ⟨a, b, coins⟩

/-- A story, values for a blank commitment, and the dialogues. -/
abbrev Tale (last : ℕ) : Type := Story last × Values × Spoken last

/-- How often the parties agree, if Alice decodes correctly. -/
def Strategy.agrees (S : Strategy 8) : ℝ := S.keeps (accident 𝔽) false false .initial

def Story.tale (s : Story last) (first : Values) (lines : Dialogues 8 (Line 𝔽)) : Tale last :=
  (s, first, inSlots last (recite (last + 1) (s.trace first).numbers lines))

/-- The tale of a run on which the parties agree, if Alice has the bit `a` and decodes correctly. -/
def tales (S : Strategy 8) (last : ℕ) (a : Bool) : Law (Tale last) :=
  (stories last a).bind fun s => (unif _).bind fun first =>
    ((script 𝔽 S (last + 1) s.a s.b).cond (·.2 = some s.a)).map fun l => s.tale first l.1

/-- Given that the parties agree, the story and its dialogues have the law `tales`. -/
theorem ex_talk_agreeing (pos : 0 < last) (S : Strategy 8) (a : Bool) (ψ : Story last → Spoken last → ℝ) :
    ((stories last a).ex fun s => (s.talk S s.plain).ex fun d => if d.2 = some s.a then ψ s d.1 else 0) =
      S.agrees * (tales S last a).ex fun t => ψ t.1 t.2.2 := by
  simp only [tales, Law.ex_bind (stories ..), ← Law.ex_const_mul (stories ..)]
  refine Law.ex_congr _ fun s => ?_
  rw [Story.talk, shortMessages_eq S s.right]
  simp only [Law.ex_bind, Law.ex_map, s.numbers_eq pos, ← Law.ex_const_mul (unif _)]
  refine Law.ex_congr _ fun first => ?_
  rw [Strategy.agrees, ← keeps_self 𝔽 S s.a, ← pr_script S (last + 1) s.a s.b, Law.pr_mul_ex_cond]
  rfl

/-- **Agreeing runs show the same trace and dialogues for both bits.** -/
theorem tales_hide (pos : 0 < last) {S : Strategy 8} (often : 0 < S.agrees) (a : Bool) :
    ((tales S last a).map fun t => (t.1.trace t.2.1, t.2.2)) = (law (Story.traceHom last false fun _ => false)).bind fun τ =>
      (agreeingScript 𝔽 S (last + 1)).map fun l => (τ, inSlots last (recite (last + 1) τ.numbers l)) := by
  ext φ
  let ψ (τ : Trace last) (l) := φ (τ, inSlots last (recite (last + 1) τ.numbers l))
  have each (b) := congrArg (Law.ex · fun τ => ((script 𝔽 S (last + 1) a b).cond (·.2 = some a)).ex fun l => ψ τ l.1)
    (Story.law_trace pos a b false fun _ => false)
  refine (Law.ex_congr (unif _) fun b => (ex_unif_pair _).symm.trans (each b)).trans ((Law.ex_comm ..).trans ?_)
  refine Law.ex_congr (law _) fun τ => mul_left_cancel₀ often.ne' (Eq.trans ?_ (ex_script_agreeing S (last + 1) a (ψ τ)))
  rw [← Law.ex_const_mul]
  refine Law.ex_congr (unif _) fun b => ?_
  rw [Strategy.agrees, ← keeps_self 𝔽 S a, ← pr_script S (last + 1) a b, Law.pr_mul_ex_cond]

end EkexMemory
