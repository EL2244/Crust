import ParityInterpolation.Definitions
import ParityInterpolation.Games.Levels

/-!
# Exploring the game (Section 6.4)

Each of `s + 1` phases runs the top level on the explored part of the game, and asks about all the positions on its lists.
If Bob has a small winning strategy, no phase answers "won". If Alice has one, each phase that gives lists explores a new
position of it.

Every phase asks the same number of questions, repeating the root if need be. So the next question is a function of the list
`known` of the questions and answers so far, and the algorithm needs no other memory.
-/

noncomputable section

namespace ParityInterpolation

open Finset Complexity

/-- The number of questions in a phase, which is enough for all the lists. -/
def batch (d : ℕ) : ℕ := (d + 2) * 2 ^ (288 * d ^ 3)

/-- The number of questions in all the phases. -/
def questions (d : ℕ) : ℕ := (2 ^ d + 1) * batch d

/-- The positions that have been seen are numbered, so that the length of their names plays no part in a phase. -/
abbrev Number (d : ℕ) := Fin (2 * questions d + 1)

theorem numbers_le {d : ℕ} (hd : 2 ≤ d) : (2 * questions d + 1) * (d + 2) ^ d ≤ (parameters d).N := by
  have grades := grades_le hd
  have pos : 0 < questions d := by unfold questions batch; positivity
  have phases : 2 ^ d + 1 ≤ 2 ^ (d + 1) := by omega
  calc _ ≤ 2 ^ 2 * questions d * (d + 2) ^ d := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 ^ 2 * (2 ^ (d + 1) * (2 ^ d * 2 ^ (288 * d ^ 3))) * (2 ^ d) ^ d := by unfold questions batch; gcongr
    _ ≤ 2 ^ (352 * d ^ 3) := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (d * d) hd])

deriving instance DecidableEq for Node

variable {V : Type} [DecidableEq V]

/-! ## The algorithm -/

section

variable (d : ℕ) (root : V) (known : List (V × Node V))

def seen : List V := root :: known.flatMap fun x => x.2.children

def nameOf (i : Number d) : V := (seen root known).getD i root

def numberOf (p : V) : Number d := Fin.ofNat _ ((seen root known).idxOf p)

/-- The move `c` from `p` in the explored part. At a terminal or an exit, the play stays where it is. -/
def moveOrStay (p : V) (c : Bool) : V := ((known.lookup p).elim [] Node.children).getD (if c then 1 else 0) p

def exploredArena : Arena (Number d) where
  owner i := (known.lookup (nameOf d root known i)).elim true Node.player
  child i c := numberOf d root known (moveOrStay known (nameOf d root known i) c)

/-- Alice's terminals are won, and each position is its own label. -/
def exploredInstance : Instance (Number d) (Number d) where
  root := numberOf d root known root
  weight _ := 1
  won := {i | known.lookup (nameOf d root known i) = some (.terminal true)}
  labels i := {i}

def phase : Answer (Fin (d + 2)) (Number d) := level d (exploredArena d root known) d _ (exploredInstance d root known)

/-- The question `j` of a phase that starts from `known`. -/
def phaseQuestion (j : ℕ) : V :=
  nameOf d root known ((sorted ((phase d root known).elim ∅ fun L => univ.biUnion L)).getD j 0)

def nextQuestion : V := phaseQuestion d root (known.take (known.length / batch d * batch d)) (known.length % batch d)

/-- The algorithm names Bob if some phase has answered "won", and otherwise Alice. -/
def named : Bool := decide (∀ k ≤ 2 ^ d, phase d root (known.take (k * batch d)) ≠ none)

end

/-- The first `n` questions, with their answers. -/
def Game.dialogue (G : Game V) (d : ℕ) : ℕ → List (V × Node V)
  | 0 => []
  | n + 1 => G.dialogue d n ++ [(nextQuestion d G.root (G.dialogue d n), G.node (nextQuestion d G.root (G.dialogue d n)))]

/-! ## One phase -/

/-- `known` holds correct answers about positions of the game. -/
def Game.Truthful (G : Game V) (known : List (V × Node V)) : Prop := ∀ x ∈ known, x.1 ∈ G.positions ∧ G.node x.1 = x.2

variable {G : Game V} {d n : ℕ} {b : Bool} {S : Finset V} {known : List (V × Node V)} {p q : V}

theorem mem_of_lookup {a : Node V} (h : known.lookup p = some a) : (p, a) ∈ known := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

omit [DecidableEq V] in
theorem Node.length_children_le (a : Node V) : a.children.length ≤ 2 := by cases a <;> simp [children]

theorem nameOf_numberOf {root : V} (short : known.length ≤ questions d) (h : p ∈ seen root known) :
    nameOf d root known (numberOf d root known p) = p := by
  have : (seen root known).length ≤ 2 * known.length + 1 := by
    simpa [seen, mul_comm] using List.sum_le_sum (l := known) fun x _ => x.2.length_children_le
  have lt := List.idxOf_lt_length_of_mem h
  rw [nameOf, numberOf, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [lt]

omit [DecidableEq V] in
/-- A play within `S` has fewer than `#S` moves: the number of members of `S` that can still be reached falls with each move. -/
theorem Game.exists_height (sub : S ⊆ G.positions) :
    ∃ height : V → ℕ, ∀ p ∈ S, height p < #S ∧ ∀ q ∈ (G.node p).children, q ∈ S → height q < height p := by
  classical
  refine ⟨fun p => #{q ∈ S | Relation.TransGen (fun p q => q ∈ (G.node p).children) p q}, fun p hp =>
    ⟨card_lt_card (filter_ssubset.2 ⟨p, hp, G.acyclic p (sub hp)⟩), fun q move hq =>
      card_lt_card ⟨fun r hr => ?_, fun h => ?_⟩⟩⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hr).1, .trans (.single move) (mem_filter.1 hr).2⟩
  · exact G.acyclic q (sub hq) (mem_filter.1 (h (mem_filter.2 ⟨hq, .single move⟩))).2

/-- **A small winning strategy is a candidate:** in the explored part, each of its plays ends at an exit or in a win. -/
theorem Game.WinningStrategy.reaches (h : G.WinningStrategy b S) (small : #S ≤ 2 ^ d) (truthful : G.Truthful known)
    (short : known.length ≤ questions d) :
    (exploredArena d G.root known).Reaches (2 ^ d) (2 ^ d) b (numberOf d G.root known G.root) fun i =>
      nameOf d G.root known i ∈ S ∧ ∀ a ∈ known.lookup (nameOf d G.root known i), a = .terminal b := by
  classical
  obtain ⟨height, falls⟩ := G.exists_height h.subset
  let Ended (p : V) := ∀ a ∈ known.lookup p, a = .terminal b
  let layer (k : ℕ) := {p ∈ S | p ∈ seen G.root known ∧ (Ended p ∨ height p + k < 2 ^ d)}
  refine ⟨fun k => (layer k).image (numberOf d G.root known),
    mem_image_of_mem _ (mem_filter.2 ⟨h.root, .head _, .inr ((falls _ h.root).1.trans_le small)⟩),
    fun k => card_image_le.trans ((card_filter_le ..).trans small), fun k _ i hi => ?_, fun i hi => ?_⟩
  all_goals
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
    obtain ⟨inS, isSeen, state⟩ := mem_filter.1 hp
    simp only [Arena.Forces, exploredArena, nameOf_numberOf short isSeen]
  swap
  · exact ⟨inS, state.resolve_right (by omega)⟩
  by_cases ended : Ended p
  · have stay (c) : moveOrStay known p c = p := by
      cases eq : known.lookup p with
      | none => simp [moveOrStay, eq]
      | some a => simp [moveOrStay, eq, ended a eq, Node.children]
    have next : p ∈ layer (k + 1) := mem_filter.2 ⟨inS, isSeen, .inl ended⟩
    simp only [stay, mem_image_of_mem _ next, exists_const, implies_true, ite_self]
  obtain ⟨a, eq, notWin⟩ : ∃ a, known.lookup p = some a ∧ a ≠ .terminal b := by simpa [Ended] using ended
  have node : G.node p = a := (truthful _ (mem_of_lookup eq)).2
  have next (q) (child : q ∈ a.children) (hq : q ∈ S) :
      numberOf d G.root known q ∈ (layer (k + 1)).image (numberOf d G.root known) :=
    mem_image_of_mem _ <| mem_filter.2 ⟨hq, .tail _ (List.mem_flatMap.2 ⟨_, mem_of_lookup eq, child⟩), .inr <| by
      have := (falls p inS).2 q (node ▸ child) hq
      have := state.resolve_left ended
      omega⟩
  obtain winner | ⟨owner, l, r⟩ := a
  · exact absurd (congrArg _ (h.terminal p inS winner node)) notWin
  simp only [moveOrStay, eq, Option.elim_some, Node.player]
  split_ifs with own
  · obtain left | right := h.own p inS l r (own ▸ node)
    exacts [⟨false, next l (.head _) left⟩, ⟨true, next r (.tail _ (.head _)) right⟩]
  · obtain ⟨left, right⟩ := h.other p inS l r (Bool.eq_not_of_ne own ▸ node)
    exact Bool.forall_bool.2 ⟨next l (.head _) left, next r (.tail _ (.head _)) right⟩

theorem exploredInstance_valid {root : V} : (exploredInstance d root known).Valid :=
  ⟨fun _ => zero_le_one, fun _ => le_rfl, fun _ _ => (sum_singleton ..).le⟩

/-- If Bob has a small winning strategy, then a phase does not answer "won". -/
theorem phase_ne_none (hd : 2 ≤ d) (bob : G.WinningStrategy false S) (small : #S ≤ 2 ^ d) (truthful : G.Truthful known)
    (short : known.length ≤ questions d) : phase d G.root known ≠ none := fun eq =>
  (level_solves hd le_rfl (numbers_le hd)).won exploredInstance_valid eq <|
    (bob.reaches small truthful short).mono fun _ ⟨_, ended⟩ won => nomatch ended _ (mem_filter.1 won).2

/-- If Alice has a small winning strategy, then a phase that gives lists asks about a new position of it. -/
theorem phase_explores (hd : 2 ≤ d) (alice : G.WinningStrategy true S) (small : #S ≤ 2 ^ d) (truthful : G.Truthful known)
    (short : known.length ≤ questions d) (lists : phase d G.root known ≠ none) :
    ∃ j < batch d, phaseQuestion d G.root known j ∈ S ∧ known.lookup (phaseQuestion d G.root known j) = none := by
  classical
  obtain ⟨L, eq⟩ := Option.ne_none_iff_exists'.1 lists
  have solves := level_solves (G := exploredArena d G.root known) hd le_rfl (numbers_le hd)
  obtain ⟨k, caught⟩ := solves.catches (H := {i | nameOf d G.root known i ∈ S ∧ known.lookup (nameOf d G.root known i) = none})
    exploredInstance_valid eq <| (alice.reaches small truthful short).mono fun i ⟨inS, ended⟩ => by
      cases answer : known.lookup (nameOf d G.root known i) with
      | none => exact .inr ⟨i, mem_filter.2 ⟨mem_univ _, inS, answer⟩, mem_singleton_self i⟩
      | some a => exact .inl (mem_filter.2 ⟨mem_univ _, ended a answer ▸ answer⟩)
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.cast_pos.1 ((quota_pos hd le_rfl).trans_le caught))
  have few : #(univ.biUnion L) ≤ batch d := by
    refine (card_biUnion_le_card_mul _ _ _ fun k _ => le_trans ?_ (listLength_le hd le_rfl k)).trans_eq (by simp [batch])
    simpa [exploredInstance] using solves.length exploredInstance_valid eq k
  obtain ⟨j, hj, atJ⟩ := List.getElem_of_mem (mem_sorted.2 (mem_biUnion.2 ⟨k, mem_univ k, (mem_inter.1 hi).2⟩))
  refine ⟨j, lt_of_lt_of_le (by simpa [sorted] using hj) few, ?_⟩
  rw [phaseQuestion, eq, Option.elim_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, atJ]
  exact (mem_filter.1 (mem_inter.1 hi).1).2

/-! ## All the phases -/

namespace Game

@[simp] theorem length_dialogue : (G.dialogue d n).length = n := by
  induction n <;> simp [dialogue, *]

theorem dialogue_prefix {m : ℕ} (h : m ≤ n) : G.dialogue d m <+: G.dialogue d n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (List.prefix_append ..)

theorem take_dialogue {m : ℕ} (h : m ≤ n) : (G.dialogue d n).take m = G.dialogue d m := by
  simpa using (List.prefix_iff_eq_take.1 (dialogue_prefix (G := G) (d := d) h)).symm

theorem Truthful.nameOf_mem (h : G.Truthful known) (i : Number d) : nameOf d G.root known i ∈ G.positions := by
  rw [nameOf, List.getD_eq_getElem?_getD]
  generalize eq : (seen G.root known)[i.val]? = o
  obtain _ | p := o
  · exact G.root_mem
  obtain rfl | child := List.mem_cons.1 (List.mem_of_getElem? eq)
  · exact G.root_mem
  obtain ⟨x, hx, child⟩ := List.mem_flatMap.1 child
  obtain ⟨position, node⟩ := h x hx
  exact G.children_mem _ position p (node ▸ child)

theorem Truthful.nextQuestion_mem (h : G.Truthful known) : nextQuestion d G.root known ∈ G.positions :=
  nameOf_mem (fun x hx => h x (List.mem_of_mem_take hx)) _

theorem truthful_dialogue : G.Truthful (G.dialogue d n) := by
  induction n with
  | zero => nofun
  | succ n ih => exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 ⟨ih.nextQuestion_mem, rfl⟩⟩

/-- By the end of a phase, all its questions have been answered. -/
theorem lookup_phaseQuestion {k j : ℕ} (hj : j < batch d) :
    (G.dialogue d ((k + 1) * batch d)).lookup (phaseQuestion d G.root (G.dialogue d (k * batch d)) j) ≠ none := by
  have asked : nextQuestion d G.root (G.dialogue d (j + k * batch d)) =
      phaseQuestion d G.root (G.dialogue d (k * batch d)) j := by
    rw [nextQuestion, length_dialogue, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj, zero_add, take_dialogue (by omega)]
  have := (dialogue_prefix (G := G) (d := d) (m := j + k * batch d + 1) (n := (k + 1) * batch d) (by linarith)).subset
    (List.mem_append_right _ (.head _))
  exact fun none => by simpa [asked] using List.lookup_eq_none_iff.1 none _ this

/-- **The player who is named has no small winning strategy.** -/
theorem named_ne (hd : 2 ≤ d) (h : G.WinningStrategy b S) (small : #S ≤ 2 ^ d) :
    named d G.root (G.dialogue d (questions d)) ≠ b := by
  classical
  have early {k : ℕ} (hk : k ≤ 2 ^ d) : k * batch d ≤ questions d := Nat.mul_le_mul_right _ (by omega)
  have spec : named d G.root (G.dialogue d (questions d)) = true ↔
      ∀ k ≤ 2 ^ d, phase d G.root (G.dialogue d (k * batch d)) ≠ none :=
    decide_eq_true_iff.trans (forall₂_congr fun k hk => by rw [take_dialogue (early hk)])
  cases b
  · rw [spec.2 fun k hk => phase_ne_none hd h small truthful_dialogue (by simpa using early hk)]
    decide
  intro eq
  -- After `k` phases, `k` positions of Alice's strategy have been explored.
  suffices ∀ k ≤ 2 ^ d + 1, k ≤ #{p ∈ S | (G.dialogue d (k * batch d)).lookup p ≠ none} from
    absurd ((this _ le_rfl).trans ((card_filter_le ..).trans small)) (by omega)
  intro k hk
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k ≤ 2 ^ d := by omega
    obtain ⟨j, hj, inS, new⟩ := phase_explores hd h small truthful_dialogue (by simpa using early hk) (spec.1 eq k hk)
    refine (ih (by omega)).trans_lt (card_lt_card ⟨fun p hp => ?_, fun sub => ?_⟩)
    · refine mem_filter.2 ⟨(mem_filter.1 hp).1, fun none => (mem_filter.1 hp).2 (List.lookup_eq_none_iff.2 fun x hx => ?_)⟩
      exact List.lookup_eq_none_iff.1 none x ((dialogue_prefix (Nat.mul_le_mul_right _ k.le_succ)).subset hx)
    · exact (mem_filter.1 (sub (mem_filter.2 ⟨inS, lookup_phaseQuestion hj⟩))).2 new

end Game

end ParityInterpolation
