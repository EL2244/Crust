import NikeParties.Basic.Efficient
import NikeParties.Space.Tree
import Shared.Complexity.Machines.SpaceCounting
import Shared.Cryptography.Ideal.Simulation

/-!
# The best way to query an unknown oracle is found in polynomial space

Nature draws a secret, which determines an oracle and a set of good outputs. A player asks some questions of `m` bits
each, and then writes an output of `m` bits. We see this as a game in which each move is one bit. The value of a
position is the number of secrets that lead to it and with which the player goes on to win. It is a sum where nature
moves and a maximum where the player moves, so polynomial space suffices to compute it, and with it the best move.
-/

noncomputable section

namespace NikeParties.Space

open Complexity
open Cryptography (QueryAlg HasQueries PSample)

/-- A position is the list of the moves so far, last move first. Nature moves when a question is complete. -/
abbrev NatureMoves (m : ℕ) (w : Word) : Prop := w.length % (m + 1) = m

/-- One move of the oracle `O` or of the player. -/
def move (m : ℕ) (strategy O : Word → Bool) (w : Word) : Word :=
  (if NatureMoves m w then O (w.take m) else strategy w) :: w

/-- The number of moves in a game with `r` questions. -/
def moves (m r : ℕ) : ℕ := r * (m + 1) + m

/-- The output of the player, after `r` questions. -/
def play (m r : ℕ) (strategy O : Word → Bool) : Word := ((move m strategy O)^[moves m r] []).take m

/-- The output of an arbitrary algorithm, whose questions and output are cut or padded to `m` bits. -/
def padAll (m : ℕ) (F : (Word → Bool) → Word) (O : Word → Bool) : Word :=
  (F fun q => O (q.takeD m false)).takeD m false

/-- A game against nature, whose secret lies in `Z`. -/
structure Game (Z : Type) where
  /-- The length of the questions and of the output. -/
  m : ℕ
  oracle : Z → Word → Bool
  Good : Z → Word → Prop

namespace Game

variable {Z : Type} (G : Game Z)

/-- Nature's moves so far are the answers of the secret `z`. -/
def Consistent (z : Z) (w : Word) : Prop :=
  ∀ b v, b :: v <:+ w → NatureMoves G.m v → b = G.oracle z (v.take G.m)

/-- The number of secrets that are consistent with the position and have the property `E`. -/
def weight (w : Word) (E : Z → Prop) : ℕ := Nat.card {z // G.Consistent z w ∧ E z}

/-- The value of a position from which `j` moves remain. -/
def value : ℕ → Word → ℕ
  | 0, w => G.weight w (G.Good · (w.take G.m))
  | j + 1, w => if NatureMoves G.m w then value j (false :: w) + value j (true :: w)
    else max (value j (false :: w)) (value j (true :: w))

/-- The best move, in a game of `n` moves. -/
def best (n : ℕ) (w : Word) : Bool :=
  decide (G.value (n - w.length - 1) (false :: w) < G.value (n - w.length - 1) (true :: w))

variable {G} {w : Word}

theorem consistent_cons {z : Z} {b : Bool} :
    G.Consistent z (b :: w) ↔ (NatureMoves G.m w → b = G.oracle z (w.take G.m)) ∧ G.Consistent z w := by
  simp only [Consistent, List.suffix_cons_iff, or_imp, forall_and]
  exact and_congr_left' ⟨fun h => h _ _ rfl, by rintro h _ _ ⟨⟩; exact h⟩

theorem weight_nil (E : Z → Prop) : G.weight [] E = Nat.card {z // E z} := by simp [weight, Consistent]

theorem weight_player (h : ¬NatureMoves G.m w) (b : Bool) : G.weight (b :: w) = G.weight w :=
  funext fun E => by simp only [weight, consistent_cons, h, false_imp_iff, true_and]

/-- The player may write any question or output. -/
theorem value_append_le (start : G.m + 1 ∣ w.length) {q : Word} (short : q.length ≤ G.m) (j : ℕ) :
    G.weight (q ++ w) = G.weight w ∧ G.value j (q ++ w) ≤ G.value (j + q.length) w := by
  induction q generalizing j with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons b q ih =>
    rw [List.length_cons] at short ⊢
    have turn : ¬NatureMoves G.m (q ++ w) := by
      obtain ⟨c, hc⟩ := start
      rw [NatureMoves, List.length_append, hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨same, le⟩ := ih (by omega) (j + 1)
    rw [Nat.add_right_comm, value, ite_eq_right turn] at le
    exact ⟨(weight_player turn b).trans same, le_trans (by cases b <;> simp) le⟩

variable [Finite Z]

theorem weight_nature (h : NatureMoves G.m w) (E : Bool → Z → Prop) :
    (G.weight w fun z => E (G.oracle z (w.take G.m)) z) =
      G.weight (false :: w) (E false) + G.weight (true :: w) (E true) := by
  classical
  have := Fintype.ofFinite Z
  simp only [weight, consistent_cons, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (G.oracle z (w.take G.m)).dichotomy with answer | answer <;> simp [h, answer]

/-- The best moves achieve the value. -/
theorem value_eq {n : ℕ} (j : ℕ) (h : w.length + j = n) :
    G.value j w = G.weight w fun z => G.Good z (((move G.m (G.best n) (G.oracle z))^[j] w).take G.m) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    have next (b : Bool) := ih (w := b :: w) (by rw [List.length_cons]; omega)
    simp only [Function.iterate_succ_apply, value, move.eq_1 _ _ _ w]
    split_ifs with turn
    · rw [next, next]
      exact (weight_nature turn fun b z => G.Good z (((move G.m (G.best n) (G.oracle z))^[j] (b :: w)).take G.m)).symm
    · rw [← weight_player turn (G.best n w), ← next, best, show n - w.length - 1 = j by omega]
      by_cases lt : G.value j (false :: w) < G.value j (true :: w) <;> simp [lt] <;> omega

theorem value_le_card (j : ℕ) (w : Word) : G.value j w ≤ Nat.card Z :=
  (value_eq j rfl).trans_le (Finite.card_subtype_le _)

/-- No algorithm with `r` questions does better. -/
theorem weight_le_value {r : ℕ} {A : QueryAlg Word Bool Word} (few : A.AtMost r) (start : G.m + 1 ∣ w.length) :
    (G.weight w fun z => G.Good z (padAll G.m A.run (G.oracle z))) ≤ G.value (moves G.m r) w := by
  have write {w : Word} (start : G.m + 1 ∣ w.length) (q : Word) :=
    value_append_le start (List.takeD_length G.m q false).le
  simp only [List.takeD_length] at write
  induction r generalizing A w with
  | zero =>
    obtain y | _ := A
    · obtain ⟨same, le⟩ := write start y 0
      simpa [value, same, moves, padAll, List.take_left' (List.takeD_length ..)] using le
    · exact few.elim
  | succ r ih =>
    -- We may assume that the algorithm does ask a first question.
    obtain ⟨q, next, fewer, run⟩ : ∃ (q : Word) (next : Bool → QueryAlg Word Bool Word),
        (∀ b, (next b).AtMost r) ∧ ∀ O, A.run O = (next (O q)).run O := by
      obtain y | ⟨q, next⟩ := A
      exacts [⟨[], fun _ => .ret y, by simp, fun _ => rfl⟩, ⟨q, next, few, fun _ => rfl⟩]
    obtain ⟨same, le⟩ := write start q (moves G.m r + 1)
    obtain ⟨c, hc⟩ := start
    have turn : NatureMoves G.m (q.takeD G.m false ++ w) := by simp [NatureMoves, hc]
    have later (b : Bool) := ih (w := b :: (q.takeD G.m false ++ w)) (fewer b) ⟨c + 1, by simp [hc]; ring⟩
    rw [value, ite_eq_left turn, show moves G.m r + 1 + G.m = moves G.m (r + 1) by unfold moves; ring] at le
    refine le_trans (le_of_eq ?_) ((add_le_add (later false) (later true)).trans le)
    rw [← weight_nature turn fun b z => G.Good z (padAll G.m (next b).run (G.oracle z)), same]
    simp only [padAll, run, List.take_left' (List.takeD_length ..)]

theorem pr_le_pr_best [Nonempty Z] (G : Game Z) {r : ℕ} {F : (Word → Bool) → Word} (few : HasQueries F r) :
    ((unif Z).pr fun z => G.Good z (padAll G.m F (G.oracle z))) ≤
      (unif Z).pr fun z => G.Good z (play G.m r (G.best (moves G.m r)) (G.oracle z)) := by
  obtain ⟨A, few, run⟩ := few
  obtain rfl : A.run = F := funext run
  have le := (G.weight_le_value few (w := []) (dvd_zero _)).trans_eq (value_eq _ (Nat.zero_add _))
  rw [weight_nil, weight_nil] at le
  rw [pr_unif', pr_unif']
  gcongr ?_ / _
  exact_mod_cast le

/-- The game in which the secret is a function of some coins. -/
def comap {Ω : Type} (G : Game Z) (draw : Ω → Z) : Game Ω := ⟨G.m, G.oracle ∘ draw, G.Good ∘ draw⟩

end Game

variable {X Z : Type} [Coded X] [Coded Z]

/-- The answers of the oracle and the good outputs are decided in polynomial space. -/
structure InSpace (G : X → Game Z) : Prop where
  m : PolyTime fun x => (G x).m
  oracle : SpaceDec enc fun p : X × Z × Word => (G p.1).oracle p.2.1 p.2.2 = true
  good : SpaceDec enc fun p : X × Z × Word => (G p.1).Good p.2.1 p.2.2

/-- The input of a test is prepared in polynomial time. -/
theorem spaceDec_comp {Y : Type} [Coded Y] {p : X → Prop} (h : SpaceDec enc p) (g : Y → X)
    (hg : PTime enc g := by polytime) : SpaceDec enc fun y => p (g y) := h.pull g hg

theorem InSpace.consistent {G : X → Game Z} (h : InSpace G) :
    SpaceDec enc fun p : X × Z × Word => (G p.1).Consistent p.2.1 p.2.2 := by
  have hm := h.m
  have one := (PDec.space (e := enc) (p := fun p : (X × Z × Word) × Word =>
      p.2 ≠ [] ∧ p.2 = p.1.2.2.drop (p.1.2.2.length - p.2.length) ∧ NatureMoves (G p.1.1).m p.2.tail) (by polytime)).imp
    ((PDec.space (p := fun p => p.2.head? = some true) (by polytime)).iff
      (spaceDec_comp h.oracle fun p : (X × Z × Word) × Word => (p.1.1, p.1.2.1, p.2.tail.take (G p.1.1).m)))
  simp only [← List.suffix_iff_eq_drop] at one
  refine (SpaceDec.all (r := fun (p : X × Z × Word) v => v ≠ [] ∧ v <:+ p.2.2 ∧ NatureMoves (G p.1).m v.tail →
      (v.head? = some true ↔ (G p.1).oracle p.2.1 (v.tail.take (G p.1).m) = true))
    (one.pull (fun p : Σ _ : X × Z × Word, Word => (p.1, p.2)) .self) PTime.self.snd.snd.length).congr fun p => ⟨?_, ?_⟩
  · rintro consistent (_ | ⟨b, v⟩) - ⟨ne, suffix, turn⟩
    exacts [(ne rfl).elim, by simp [← consistent b v suffix turn]]
  · exact fun all b v suffix turn => by simpa using all (b :: v) suffix.length_le ⟨nofun, suffix, turn⟩

/-- The values are computed in polynomial space, when the secret is computed from `r` fair coins. -/
theorem InSpace.value {G : X → Game Z} (h : InSpace G) {r : X → ℕ} {draw : X → Word → Z} (hr : PolyTime r)
    (hdraw : PolyTime fun p : X × Word => draw p.1 p.2) :
    SpaceFun enc fun p : X × ℕ × Word =>
      Binary.mk (((G p.1).comap fun c : Fin (r p.1) → Bool => draw p.1 (List.ofFn c)).value p.2.1 p.2.2) := by
  have hm := h.m
  let G' (x : X) := (G x).comap fun c : Fin (r x) → Bool => draw x (List.ofFn c)
  have small (x j w) : (G' x).value j w < 2 ^ (r x + 1) :=
    (Game.value_le_card j w).trans_lt (by simpa using Nat.pow_lt_pow_succ one_lt_two)
  have wins := (spaceDec_comp h.consistent
    fun p : ((X × ℕ × Word) × Word) × Word => (p.1.1.1, draw p.1.1.1 p.2, p.1.2 ++ p.1.1.2.2)).and
    (spaceDec_comp h.good fun p => (p.1.1.1, draw p.1.1.1 p.2, (p.1.2 ++ p.1.1.2.2).take (G p.1.1.1).m))
  have leaves := SpaceDec.count (e := ext enc fun _ : X × ℕ × Word => Word) (m := fun p => r p.1.1)
    (r := fun p c => (G p.1.1).Consistent (draw p.1.1 c) (p.2 ++ p.1.2.2) ∧
      (G p.1.1).Good (draw p.1.1 c) ((p.2 ++ p.1.2.2).take (G p.1.1).m))
    (wins.pull (fun p : Σ _ : Σ _ : X × ℕ × Word, Word, Word => ((p.1.1, p.1.2), p.2)) .self) (by polytime)
  exact spaceFun_root (e := enc) (V := fun p : X × ℕ × Word => {v : Binary ℕ // v.val < 2 ^ (r p.1 + 1)})
    (n := fun p => p.2.1) (fun p j w => ⟨⟨(G' p.1).value j (w ++ p.2.2)⟩, small ..⟩)
    (fun p w u v => ⟨⟨(if NatureMoves (G p.1).m (w ++ p.2.2) then u.1.val + v.1.val else max u.1.val v.1.val) %
      2 ^ (r p.1 + 1)⟩, Nat.mod_lt _ (by positivity)⟩)
    (fun p j w => Subtype.ext (congrArg Binary.mk (Nat.mod_eq_of_lt (small p.1 (j + 1) (w ++ p.2.2))).symm))
    ((SmallIf.lt_two_pow (k := fun p : X × ℕ × Word => r p.1 + 1) (PTime.pbound (by polytime))).imp
      fun _ h => ⟨h.1, fun p v => h.2 p v.1 v.2⟩)
    (by polytime) leaves (by polytime)

/-- **A strategy in polynomial space does as well as any algorithm with the same number of questions.** -/
theorem InSpace.exists_best {G : X → Game Z} (h : InSpace G) {μ : X → Law Z} (hμ : PSample enc μ) {r : X → ℕ}
    (hr : PolyTime r) :
    ∃ strategy : X → Word → Bool, (SpaceDec enc fun p : X × Word => strategy p.1 p.2 = true) ∧
      ∀ x F, HasQueries F (r x) → ((μ x).pr fun z => (G x).Good z (padAll (G x).m F ((G x).oracle z))) ≤
        (μ x).pr fun z => (G x).Good z (play (G x).m (r x) (strategy x) ((G x).oracle z)) := by
  have hm := h.m
  obtain ⟨coins, draw, hcoins, hdraw, eq⟩ := exists_tape hμ
  let G' (x : X) := (G x).comap fun c : Fin (coins x) → Bool => draw x (List.ofFn c)
  refine ⟨fun x => (G' x).best (moves (G x).m (r x)), ?_, fun x F few => ?_⟩
  · have values := h.value hcoins.polyTime (hdraw.pull (fun p : X × Word => ⟨p.1, p.2⟩) .self).polyTime
    have after (b : Bool) := values.pull _
      (show PTime enc fun p : X × Word => (p.1, moves (G p.1).m (r p.1) - p.2.length - 1, b :: p.2) by polytime)
    exact (((after false).pair (after true)).test (fun _ v => v.1.val < v.2.val) (by polytime)).congr
      fun _ => decide_eq_true_iff
  · rw [eq]
    exact (G' x).pr_le_pr_best few

end NikeParties.Space
