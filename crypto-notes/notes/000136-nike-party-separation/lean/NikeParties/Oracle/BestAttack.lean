import NikeParties.Fixed.Insecure
import NikeParties.Oracle.Programs
import NikeParties.Space.Game
import NikeParties.Space.Seeded

/-!
# With an oracle for PSPACE, the best attack is efficient

The paper goes through the attack of Theorem 6.1 and checks that each step can be done with an oracle for PSPACE. We use
that theorem only to know that a good attack exists, and let the oracle find the best one.

Eve's task is a game against nature. Nature draws the parties' tapes and a seed for the table. Eve asks for bits of the
table's answers, and outputs a guess. She wins if the table fits what she already knows, the transcript is the one that
she has seen, and the guess is right. The oracle tells her the best moves in this game, and she plays them against the
true table.
-/

noncomputable section

namespace NikeParties

open Complexity Fixed Space
open Cryptography (Agrees Possible given HasQueries)
open Cryptography.QueryAlg

variable {k d m N : ℕ} {T : Table} {H : Oracle}

/-! ## Playing a strategy against the table -/

/-- The question to the ideal key exchange that a string of `m` bits stands for. -/
def toQuestion (m : ℕ) (u : Word) : Word := false :: (encode (decode (Query × ℕ) u)).take m

/-- Play a game of `r` questions. Nature's moves come from the table, and the player's from asking `H`. -/
def player (H : Oracle) (m r : ℕ) (hint : Word → Word) : Alg Word :=
  (questions H (fun l => if NatureMoves m l.reverse then toQuestion m (l.reverse.take m) else true :: hint l.reverse)
    (moves m r)).map fun l => l.reverse.take m

theorem run_player (m r : ℕ) (hint : Word → Word) :
    (player H m r hint).run T.answer = play m r (fun w => H (hint w)) fun u => world T H (toQuestion m u) := by
  rw [player, run_map, play]
  congr 1
  induction moves m r with
  | zero => rfl
  | succ j ih =>
    rw [run_questions_succ, List.reverse_concat, ih, Function.iterate_succ_apply', apply_ite (world T H)]
    rfl

theorem asksShort_player (m r : ℕ) (hint : Word → Word) : AsksShort (player H m r hint) m := by
  refine (asksShort_questions (fun l w eq => ?_) _).map _
  split_ifs at eq <;> cases eq
  exact List.length_take_le ..

theorem runs_player {X : Type} [Coded X] (m r : X → ℕ) (hint : X × Word → Word) (hm : PolyTime m := by polytime)
    (hr : PolyTime r := by polytime) (hhint : PolyTime hint := by polytime) :
    Runs H fun x => player H (m x) (r x) fun w => hint (x, w) :=
  (Runs.questions (fun x l => if NatureMoves (m x) l.reverse then toQuestion (m x) (l.reverse.take (m x))
    else true :: hint (x, l.reverse)) fun x => moves (m x) (r x)).map fun x l => l.reverse.take (m x)

/-- Enough bits for a question about the table, or for a guess. -/
def moveLength (k d N : ℕ) : ℕ := lengthLimit k N + 24 * N + 4 + 2 * d

/-- Any algorithm can be made to ask for one bit at a time. -/
theorem exists_bitwise {q : ℕ} {A : Alg Word} (few : A.AtMost q) (k d N : ℕ) (H : Oracle) :
    ∃ F : (Word → Bool) → Word, HasQueries F (q * (12 * N + 1)) ∧ ∀ T ∈ (randomTable k N).support,
      (F fun u => world T H (toQuestion (moveLength k d N) (u.takeD (moveLength k d N) false))) = A.run T.answer := by
  let read (O : Word → Bool) (x : Query) : Word :=
    if codeLength x ≤ lengthLimit k N then decode Word ((List.range (12 * N + 1)).map fun i => O (encode (x, i)))
    else []
  refine ⟨fun O => A.run (read O), few.hasQueries.comp fun x => ?_, fun T hT => congrArg A.run (funext fun x => ?_)⟩ <;>
    by_cases short : codeLength x ≤ lengthLimit k N <;> simp only [read, short, ite_true, ite_false]
  · exact ((HasQueries.listMap _ fun i _ => .query (encode (x, i))).map _).mono (by simp)
  · exact .const _
  · refine (congrArg _ (List.map_congr_left fun i hi => ?_)).trans
      (decode_bitsOf ((codeLength_word_le _).trans (by linarith [length_answer_le hT x])))
    have fits : codeLength (x, i) ≤ moveLength k d N := by
      rw [codeLength_pair, codeLength_nat, moveLength]
      linarith [List.mem_range.1 hi]
    rw [toQuestion, decode_takeD fits, List.take_of_length_le fits]
    rfl
  · exact (answer_eq_nil hT (not_le.1 short)).symm

/-! ## Eve's game -/

/-- The table fits `fixed`, the execution has the transcript `τ`, and the guess is right. -/
def Wins (P : OracleProtocol m) (fixed : View) (τ : Transcript m) (tapes : Word × (Fin m → Word)) (T : Table)
    (guess : Fin m × Word) : Prop :=
  ((execute P tapes).run T.answer).1 = τ ∧ Agrees T fixed ∧ Hits ((execute P tapes).run T.answer) guess

theorem hasQueries_wins {P : OracleProtocol m} {A : Alg (Fin m × Word)} {a b : ℕ} (hP : P.AsksAtMost a)
    (hA : A.AtMost b) (fixed : View) (τ : Transcript m) (tapes : Word × (Fin m → Word)) :
    HasQueries (fun T : Table => Wins P fixed τ tapes T (A.run T.answer)) (a * 2 + b * 2 + fixed.length * 1) :=
  ((((atMost_byPoints (atMost_execute hP tapes)).hasQueries.pair (atMost_byPoints hA).hasQueries).pair
    (HasQueries.listMap fixed fun e _ => .query e.1)).map
      fun ((e, guess), values) => e.1 = τ ∧ values = fixed.map Prod.snd ∧ Hits e guess).congr fun T => by
    simp only [run_byPoints, List.map_inj_left, Wins, Agrees]

/-- An attack that wins more often for each transcript succeeds more often. -/
theorem hitRate_le_of_wins {P : OracleProtocol m} {μ : Law Table} {fixed : View} (possible : Possible μ fixed)
    {A E : Attacker m}
    (h : ∀ τ, (((allTapes P).prod μ).pr fun w => Wins P fixed τ w.1 w.2 ((A τ).run w.2.answer)) ≤
      ((allTapes P).prod μ).pr fun w => Wins P fixed τ w.1 w.2 ((E τ).run w.2.answer)) :
    (given μ fixed).ex (hitRate P A) ≤ (given μ fixed).ex (hitRate P E) := by
  classical
  let ν := (allTapes P).prod μ
  let transcript (w : _ × Table) := ((execute P w.1).run w.2.answer).1
  have split (A : Attacker m) : (given μ fixed).ex (hitRate P A) =
      (∑ τ ∈ ν.support.image transcript, ν.pr fun w => Wins P fixed τ w.1 w.2 ((A τ).run w.2.answer)) /
        μ.pr (Agrees · fixed) :=
    calc _ = (allTapes P).ex fun tapes => (given μ fixed).pr fun T : Table =>
          Hits ((execute P tapes).run T.answer) ((A (transcript (tapes, T))).run T.answer) := by
          unfold hitRate
          simp only [execution_eq_execute, Law.pr_map]
          exact Law.ex_comm ..
      _ = (ν.pr fun w => Wins P fixed (transcript w) w.1 w.2 ((A (transcript w)).run w.2.answer)) /
          μ.pr (Agrees · fixed) := by
          simp only [given, Law.pr_cond possible.pos, Law.ex_div_const, ν, Law.pr_prod, Wins, transcript, true_and]
      _ = _ := by
          congr 1
          simp only [Law.pr, ← Law.ex_sum]
          refine ν.ex_congr_support fun w hw => ?_
          rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem transcript hw)]
          exact fun τ _ other => ite_eq_right fun wins => other wins.1.symm
  rw [split, split]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => h τ) possible.pos.le

/-- What Eve is given: the budget and the description of a protocol, a partial oracle, and a transcript. -/
abbrev Request (m : ℕ) : Type := (ℕ × Description m) × View × Transcript m

variable [NeZero d]

/-- The guess that a string stands for. -/
def toGuess (k d : ℕ) [NeZero d] (u : Word) : Fin (k + d) × Word :=
  (alice k (decode (Fin d × Word) u).1, (decode (Fin d × Word) u).2)

/-- Nature's secret consists of the parties' tapes and the seed of a table. -/
def eveGame (G : Seeded k) (H : Oracle) (x : Request (k + d)) :
    Space.Game ((Word × (Fin (k + d) → Word)) × (ℕ × ℕ) × Word) where
  m := moveLength k d x.1.1
  oracle z u := world (G.table z.2) H (toQuestion (moveLength k d x.1.1) u)
  Good z u := Wins (x.1.2.protocol H x.1.1) x.2.1 x.2.2 z.1 (G.table z.2) (toGuess k d u)

theorem inSpace_eveGame (G : Seeded k) (hH : CompleteFor PSPACE {w | H w}) : InSpace (eveGame (d := d) G H) := by
  classical
  have table := G.polyTime_table
  have answer : H.Computes fun p : ((ℕ × ℕ) × Word) × Query => (G.table p.1).answer p.2 :=
    (Oracle.Computes.of_ptime fun p : ((ℕ × ℕ) × Word) × Query => p.2.fields.2.elim (G.table p.1 (.g p.2.privateKey))
      fun Y => G.table p.1 (.f (insert (G.table p.1 (.g p.2.privateKey)) Y))).congr (by rintro ⟨s, _ | _⟩ <;> rfl)
  let I := Request (k + d) × ((Word × (Fin (k + d) → Word)) × (ℕ × ℕ) × Word) × Word
  refine ⟨by dsimp only [eveGame]; polytime, Oracle.Computes.spaceDec ?_ hH, Oracle.Computes.spaceDec ?_ hH⟩
  · exact ((answer.worlds .self).pull fun p : I => (p.2.1.2, toQuestion (moveLength k d p.1.1.1) p.2.2)).congr
      fun _ => Bool.decide_eq_true
  · exact (((runs_execute H (k + d) G.table answer .self).pull fun p : I => (p.2.1.2, p.1.1, p.2.1.1)).map
      fun p out => decide (out.1.1 = p.1.2.2 ∧ Agrees (G.table p.2.1.2) p.1.2.1 ∧ Hits out.1 (toGuess k d p.2.2))).congr
        fun _ => decide_eq_decide.2 .rfl

/-- A right guess is short, so it survives being written as a move. -/
theorem hits_toGuess {D : Description (k + d)} {tapes : Word × (Fin (k + d) → Word)} {j : Fin d} {z : Word}
    (h : Hits ((execute (D.protocol H N) tapes).run T.answer) (alice k j, z)) :
    toGuess k d ((encode (j, z)).takeD (moveLength k d N) false) = (alice k j, z) := by
  have short : z.length ≤ N := by
    rw [Hits, orDefault] at h
    split_ifs at h
    exacts [by simp [List.mem_singleton.1 (show z ∈ _ from h)], Description.length_key_le h]
  rw [toGuess, decode_takeD]
  rw [codeLength_pair, show codeLength j = _ from codeLength_nat j, moveLength]
  linarith [codeLength_word_le z, j.2, (lengthLimit k N).zero_le]

/-- An efficient attack on each described protocol, under each partial oracle. When the protocol has the budget `N`, it
is at least as good as any attack with `q N` queries. -/
structure BestAttack (k d : ℕ) (H : Oracle) (q : ℕ → ℕ) where
  attack : ℕ × Description (k + d) → View → Attacker (k + d)
  /-- A bound on the number and the length of its queries, which does not depend on the partial oracle. -/
  cost : ℕ → ℕ
  polyTime_cost : PolyTime cost
  few : ∀ x fixed τ, (attack x fixed τ).AtMost (cost x.1)
  short : ∀ x fixed τ, AsksShort (attack x fixed τ) (cost x.1)
  names : ∀ x fixed τ answer, ((attack x fixed τ).run answer).1 < d
  runs : Runs H fun x : Request (k + d) => attack x.1 x.2.1 x.2.2
  isBest : ∀ N D fixed, Possible (randomTable k N) fixed →
    IsBest (q N) (Description.protocol D H N) (given (randomTable k N) fixed) (attack (N, D) fixed)

theorem BestAttack.nonempty (hH : CompleteFor PSPACE {w | H w}) (q : ℕ → ℕ) (hq : PolyTime q := by polytime) :
    Nonempty (BestAttack k d H q) := by
  obtain ⟨G⟩ := Seeded.nonempty k
  have length := G.polyTime_length
  let r (N : ℕ) := q N * (12 * N + 1)
  let cost (N : ℕ) := moves (moveLength k d N) (r N)
  have hcost : PolyTime cost := by unfold cost r; polytime
  -- The seed has to fool the protocol, the attack, and the comparison with the partial oracle.
  let sizes (x : Request (k + d)) :=
    (x.1.1, (x.1.1 + (k + d) * (x.1.1 + x.1.1)) * 2 + cost x.1.1 * 2 + x.2.1.length * 1)
  let secret (x : Request (k + d)) :=
    (allTapes (x.1.2.protocol H x.1.1)).prod ((randomWord (G.length (sizes x))).map (sizes x, ·))
  have hsizes : PTime enc sizes := by unfold sizes; polytime
  have sample : Cryptography.PSample enc secret :=
    ((psample_allTapes H (k + d)).pull _ PTime.self.fst).prod
      ((psample_randomWord (length.ptime.pull _ hsizes)).map (hsizes.weaken.pair .var))
  have fooled (N D fixed τ) {A : Alg (Fin (k + d) × Word)} (few : A.AtMost (cost N)) :
      (((allTapes (Description.protocol D H N)).prod (randomTable k N)).pr fun w =>
        Wins (D.protocol H N) fixed τ w.1 w.2 (A.run w.2.answer)) =
      (secret ((N, D), fixed, τ)).pr fun z =>
        Wins (D.protocol H N) fixed τ z.1 (G.table z.2) (A.run (G.table z.2).answer) :=
    (allTapes _).ex_congr fun tapes => (G.pr_eq N _ _ (hasQueries_wins (D.asksAtMost H le_rfl) few fixed τ tapes)).symm
  obtain ⟨strategy, space, best⟩ :=
    (inSpace_eveGame G hH).exists_best sample (r := fun x => r x.1.1) (by unfold r; polytime)
  obtain ⟨hint, hhint, tells⟩ := exists_question space hH
  let attack (x : ℕ × Description (k + d)) (fixed : View) (τ : Transcript (k + d)) :=
    (player H (moveLength k d x.1) (r x.1) fun w => hint ((x, fixed, τ), w)).map (toGuess k d)
  have few (x fixed τ) : (attack x fixed τ).AtMost (cost x.1) := ((atMost_questions ..).map _).map _
  refine ⟨attack, cost, hcost, few, fun _ _ _ => ((asksShort_player _ _ _).map _).mono (Nat.le_add_left ..),
    fun _ _ _ _ => by simp [attack, toGuess, alice], ?_, fun N D fixed possible j A cheap => ?_⟩
  · exact (runs_player (fun x : Request (k + d) => moveLength k d x.1.1) (fun x => q x.1.1 * (12 * x.1.1 + 1))
      hint).map fun _ => toGuess k d
  refine hitRate_le_of_wins possible fun τ => ?_
  have within : q N ≤ cost N :=
    le_add_right ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨F, hF, same⟩ := exists_bitwise (cheap τ) k d N H
  rw [fooled N D fixed τ (((cheap τ).map _).mono within), fooled N D fixed τ (few (N, D) ..)]
  simp only [attack, run_map, run_player, tells]
  refine le_trans (Law.pr_mono_support _ fun z hz wins => ?_)
    (best ((N, D), fixed, τ) _ (hF.map fun key => encode (j, key)))
  obtain ⟨seed, -, eq⟩ := Law.mem_support_map.1 (Law.mem_support_prod.1 hz).2
  simp only [eveGame, padAll, same (G.table z.2) (eq ▸ G.mem_support ..), hits_toGuess wins.2.2, wins]

end NikeParties
