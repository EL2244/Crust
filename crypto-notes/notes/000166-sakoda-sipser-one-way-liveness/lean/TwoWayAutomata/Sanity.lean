import TwoWayAutomata.Main
import TwoWayAutomata.Regular

/-!
# Checks on the definitions

A lower bound says little if its model is too weak, or if nothing meets its hypothesis. Two of the statements are
already evidence that the model is strong: `ExponentialSuffices`, and `ShortWordsAutomaton`, whose automaton turns many
times.
-/

namespace TwoWayAutomata

open Relation

/-- A word is live if and only if some path runs from its first column to its last. -/
theorem mem_live_iff_path {H : Type} (Γ : Set (BoolMatrix H)) (w : List Γ) :
    w ∈ Live Γ ↔ ∃ lane : ℕ → H, ∀ i (_ : i < w.length), (lane i, lane (i + 1)) ∈ w[i].1 :=
  BoolMatrix.ne_empty_iff.trans (by simpa using (BoolMatrix.exists_path_iff Subtype.val w ⊤ ⊤).symm)

/-- Both kinds of two-way automata recognize exactly the regular languages. In particular, every nondeterministic one
has a deterministic equivalent, so the lower bounds do not hold for want of an automaton. -/
theorem isRegular_tfae {α : Type} (L : Language α) :
    [L.IsRegular, ∃ s, ∃ M : TwoDFA α (Fin s), M.accepts = L, ∃ s, ∃ N : TwoNFA α (Fin s), N.accepts = L].TFAE := by
  tfae_have 1 → 2 := fun ⟨_, _, D, hD⟩ => ⟨_, hD ▸ TwoDFA.accepts_ofDFA D ▸ TwoDFA.exists_numbered _ rfl⟩
  tfae_have 2 → 3 := fun ⟨s, M, hM⟩ => ⟨s, M.toTwoNFA, M.accepts_toTwoNFA.trans hM⟩
  tfae_have 3 → 1 := fun ⟨_, N, hN⟩ => hN ▸ N.isRegular
  tfae_finish

/-- The gap does not come from allowing many initial states, since one more state can stand for all of them. -/
theorem exists_nfa_with_one_start {α K : Type} (N : NFA α K) :
    ∃ N' : NFA α (Option K), N'.start = {none} ∧ N'.accepts = N.accepts := by
  let standsFor (q : Option K) : Set K := q.elim N.start singleton
  let N' : NFA α (Option K) :=
    { start := {none}
      step q a := some '' N.stepSet (standsFor q) a
      accept := {q | ∃ p ∈ standsFor q, p ∈ N.accept} }
  have same (w : List α) (C : Set K) : w ∈ N'.acceptsFrom (some '' C) ↔ w ∈ N.acceptsFrom C := by
    induction w generalizing C with
    | nil => simp [N', standsFor]
    | cons a w ih =>
      rw [NFA.cons_mem_acceptsFrom, NFA.cons_mem_acceptsFrom, ← ih]
      simp [NFA.stepSet, N', standsFor, Set.image_iUnion]
  refine ⟨N', rfl, Language.ext fun w => show w ∈ N'.acceptsFrom {none} ↔ w ∈ N.acceptsFrom N.start from ?_⟩
  cases w with
  | nil => simp [N', standsFor]
  | cons a w => rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.cons_mem_acceptsFrom]; exact same w _

/-- The hypothesis of Theorem 1.1 can be met. -/
theorem exists_automaton_for_liveness (h : ℕ) (Γ : Set (BoolMatrix (Fin h))) :
    ∃ M : TwoDFA Γ (Fin (2 ^ h)), M.accepts = Live Γ :=
  liveness_by_guessing h Γ ▸ exponential_suffices Γ h _

/-- So can the hypothesis of the lower bound on equations, and a linear cover exists. -/
theorem exists_equations_for_liveness (h : ℕ) [NeZero h] (hh : 2 ≤ h) (Γ : Set (BoolMatrix (Fin h)))
    (four : fourLetters h ⊆ Γ) :
    (∃ S : LinearSystem 𝔽₂ Γ (Fin (2 * 2 ^ h) → 𝔽₂), ∀ w, S.Solvable w ↔ w ∉ Live Γ) ∧
      Nonempty (LinearCover 𝔽₂ (Fin (2 * 2 ^ h) → 𝔽₂) (Fin h)) := by
  obtain ⟨M, hM⟩ := exists_automaton_for_liveness h Γ
  obtain ⟨S, hS⟩ := determinism_gives_equations Γ _ M
  rw [hM] at hS
  exact ⟨⟨S, hS⟩, S.nonempty_cover hh Subtype.val (by simpa using four) fun w => (hS w).trans not_not⟩

/-- Over the four letters some word is live and some word is not, so an automaton that ignores its input fails. -/
theorem exists_live_and_not_live (h : ℕ) [NeZero h] (hh : 2 ≤ h) :
    (∃ w, w ∈ Live (fourLetters h)) ∧ ∃ w, w ∉ Live (fourLetters h) := by
  obtain ⟨w, hw⟩ := BoolMatrix.exists_word hh (Subtype.val : fourLetters h → _) (by simp) (BoolMatrix.diagonal_mem ∅)
  refine ⟨⟨[], BoolMatrix.ne_empty_iff.2 ⟨0, 0, rfl⟩⟩, w, not_not.2 (hw.trans ?_)⟩
  ext ⟨x, y⟩; simp

/-- Go left to the end marker in the state `none`, and then run `D`. -/
theorem Decided.dfa {α K : Type} [Fintype K] (D : DFA α K) : Decided (Fintype.card K + 1) (· ∈ D.accepts) := by
  classical
  let M : TwoDFA α (Option K) :=
    { start := none
      δ := fun
        | none, σ => if σ = .leftEnd then .go (some D.start) .right else .go none .left
        | some p, .letter a => .go (some (D.step p a)) .right
        | some p, _ => if p ∈ D.accept then .accept else .reject
      not_left := by rintro (_ | p) r <;> dsimp only <;> split_ifs <;> simp_all
      not_right := by rintro (_ | p) r <;> dsimp only <;> split_ifs <;> simp_all }
  refine ⟨_, inferInstance, M, by simp, fun w i => ?_⟩
  have run (i : ℕ) (hi : i ≤ w.length) (p : K) : M.Answers w (w.drop i ∈ D.acceptsFrom p) (some p) (i + 1) := by
    induction hi using Nat.decreasingInduction generalizing p with
    | self =>
      by_cases h : p ∈ D.accept
      · exact .accept (by rw [tape_of_ge le_rfl]; exact ite_eq_left h) (by simpa [DFA.mem_acceptsFrom] using h)
      · exact .reject (by rw [tape_of_ge le_rfl]; exact ite_eq_right h) (by simpa [DFA.mem_acceptsFrom] using h)
    | of_succ i hi ih =>
      rw [List.drop_eq_getElem_cons hi]
      exact .go (by rw [tape_of_lt hi]) (ih _)
  induction i with
  | zero => exact .go (ite_eq_left rfl) (run 0 (Nat.zero_le _) _)
  | succ i ih => exact .go (ite_eq_right (mt tape_eq_leftEnd.1 i.succ_ne_zero)) ih

/-- Theorem 1.1 fails without the letter that adds an edge. If no letter branches, an automaton follows one lane, and
goes back to try the next when it breaks. -/
theorem exists_automaton_without_branching (h : ℕ) [NeZero h] (Γ : Set (BoolMatrix (Fin h)))
    (straight : ∀ A ∈ Γ, ∀ x y y', (x, y) ∈ A → (x, y') ∈ A → y = y') :
    ∃ s ≤ h * (h + 2), ∃ M : TwoDFA Γ (Fin s), M.accepts = Live Γ := by
  classical
  let D (u : Fin h) : DFA Γ (Option (Fin h)) :=
    { start := some u
      step q a := q.bind fun x => if next : ∃ y, (x, y) ∈ a.1 then some next.choose else none
      accept := {q | q ≠ none} }
  have dead (u) (w : List Γ) : w ∉ (D u).acceptsFrom none := by
    induction w with
    | nil => simp [D, DFA.mem_acceptsFrom]
    | cons a w ih => exact ih
  have follow (u) (w : List Γ) (x) : w ∈ (D u).acceptsFrom (some x) ↔ ∃ v, (x, v) ∈ (w.map Subtype.val).prod := by
    induction w generalizing x with
    | nil => simp [D, DFA.mem_acceptsFrom]
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, BoolMatrix.mem_mul]
      change w ∈ (D u).acceptsFrom (if next : ∃ y, (x, y) ∈ a.1 then some next.choose else none) ↔ _
      split_ifs with next
      · rw [ih]
        exact ⟨fun ⟨v, hv⟩ => ⟨v, _, next.choose_spec, hv⟩,
          fun ⟨v, y, hy, hv⟩ => ⟨v, straight _ a.2 _ _ _ hy next.choose_spec ▸ hv⟩⟩
      · exact iff_of_false (dead u w) fun ⟨_, y, hy, _⟩ => next ⟨y, hy⟩
  obtain ⟨K, _, M, card, answers⟩ := Decided.any fun u => Decided.dfa (D u)
  obtain ⟨M', same⟩ := M.exists_numbered rfl
  refine ⟨_, by simpa using card, M', same.trans (Language.ext fun w => (answers w 0).acceptsFrom_iff.trans ?_)⟩
  exact (exists_congr fun u => follow u w u).trans BoolMatrix.ne_empty_iff.symm

/-- Running forever is not accepting: an automaton that never leaves its first configuration accepts no word. -/
theorem accepts_eq_empty_of_loop {α K : Type} (M : TwoDFA α K) (loop : M.δ M.start .leftEnd = .go M.start .stay)
    (w : List α) : w ∉ M.accepts := by
  have never {p i} (h : M.AcceptsFrom w p i) : p = M.start → i = 0 → False := by
    induction h with
    | accept h => rintro rfl rfl; cases loop.symm.trans h
    | go h _ ih => rintro rfl rfl; cases loop.symm.trans h; exact ih rfl rfl
  exact fun h => never h rfl rfl

/-- The model includes acceptance by final states, with no extra state. Take an automaton with a partial transition
function, and say that it accepts if its computation ever reaches a final configuration. Whether a configuration is
final may depend on the state and on the symbol, which covers acceptance anywhere and acceptance on an end marker. -/
theorem exists_twoDFA_of_final_states {α K : Type} (start : K) (next : K → TapeSymbol α → Option (K × Move))
    (final : K → TapeSymbol α → Prop) (not_left : ∀ p r, next p .leftEnd ≠ some (r, .left))
    (not_right : ∀ p r, next p .rightEnd ≠ some (r, .right)) :
    let Step (w : List α) (c c' : K × ℕ) := ∃ d, next c.1 (tape w c.2) = some (c'.1, d) ∧ c'.2 = d.apply c.2
    ∃ M : TwoDFA α K, ∀ w, w ∈ M.accepts ↔ ∃ c, ReflTransGen (Step w) (start, 0) c ∧ final c.1 (tape w c.2) := by
  classical
  intro Step
  let δ (p : K) (σ : TapeSymbol α) : Transition K :=
    if final p σ then .accept else match next p σ with | some (r, d) => .go r d | none => .reject
  have accept {p σ} : δ p σ = .accept ↔ final p σ := by grind
  have go {p σ r d} : δ p σ = .go r d ↔ ¬ final p σ ∧ next p σ = some (r, d) := by grind
  let M : TwoDFA α K := ⟨start, δ, fun p r h => not_left p r (go.1 h).2, fun p r h => not_right p r (go.1 h).2⟩
  have sound {w p i} (h : M.AcceptsFrom w p i) : ∃ c, ReflTransGen (Step w) (p, i) c ∧ final c.1 (tape w c.2) := by
    induction h with
    | accept h => exact ⟨_, .refl, accept.1 h⟩
    | go h _ ih => exact ih.imp fun c ⟨reach, last⟩ => ⟨.head ⟨_, (go.1 h).2, rfl⟩ reach, last⟩
  have complete {w c c'} (h : ReflTransGen (Step w) c c') (last : final c'.1 (tape w c'.2)) :
      M.AcceptsFrom w c.1 c.2 := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .accept (accept.2 last)
    | @head c _ step _ ih =>
      obtain ⟨d, step, moved⟩ := step
      by_cases now : final c.1 (tape w c.2)
      exacts [.accept (accept.2 now), .go (go.2 ⟨now, step⟩) (moved ▸ ih)]
  exact ⟨M, fun w => ⟨sound, fun ⟨_, reach, last⟩ => complete reach last⟩⟩

/-- The model also includes, with no extra state, the automata that halt by moving right from `⊣` and accept if they do
so in a given state. This is the convention of Adeogun and Kapoutsis. -/
theorem exists_twoDFA_of_falling_off {α K : Type} (start good : K) (next : K → TapeSymbol α → K × Move)
    (not_left : ∀ p, (next p .leftEnd).2 ≠ .left) :
    let Step (w : List α) (c c' : K × ℕ) :=
      c.2 ≤ w.length + 1 ∧ c' = ((next c.1 (tape w c.2)).1, (next c.1 (tape w c.2)).2.apply c.2)
    ∃ M : TwoDFA α K, ∀ w, w ∈ M.accepts ↔ ReflTransGen (Step w) (start, 0) (good, w.length + 2) := by
  classical
  intro Step
  let δ (p : K) (σ : TapeSymbol α) : Transition K :=
    if σ = .rightEnd ∧ (next p σ).2 = .right then (if (next p σ).1 = good then .accept else .reject)
    else .go (next p σ).1 (next p σ).2
  have accept {p σ} : δ p σ = .accept ↔ σ = .rightEnd ∧ next p σ = (good, .right) := by grind
  have go {p σ r d} : δ p σ = .go r d ↔ (σ = .rightEnd → d ≠ .right) ∧ next p σ = (r, d) := by grind
  let M : TwoDFA α K :=
    ⟨start, δ, fun p r h => not_left p (congrArg Prod.snd (go.1 h).2), fun p r h => (go.1 h).1 rfl rfl⟩
  have sound {w p i} (h : M.AcceptsFrom w p i) (hi : i ≤ w.length + 1) :
      ReflTransGen (Step w) (p, i) (good, w.length + 2) := by
    induction h with
    | @accept p i h =>
      obtain ⟨last, step⟩ := accept.1 h
      obtain rfl : i = w.length + 1 := hi.antisymm (tape_eq_rightEnd.1 last)
      exact .single ⟨hi, by rw [step]; rfl⟩
    | go h _ ih => exact .head ⟨hi, by rw [(go.1 h).2]⟩ (ih (apply_le hi (go.1 h).1))
  have complete {w c} (h : ReflTransGen (Step w) c (good, w.length + 2)) (hi : c.2 ≤ w.length + 1) :
      M.AcceptsFrom w c.1 c.2 := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact absurd hi (Nat.not_succ_le_self _)
    | @head c _ step rest ih =>
      obtain ⟨-, rfl⟩ := step
      by_cases stays : tape w c.2 = .rightEnd → (next c.1 (tape w c.2)).2 ≠ .right
      · exact .go (go.2 ⟨stays, rfl⟩) (ih (apply_le hi stays))
      · obtain ⟨last, right⟩ : tape w c.2 = .rightEnd ∧ (next c.1 (tape w c.2)).2 = .right := by simpa using stays
        have := tape_eq_rightEnd.1 last
        obtain same | ⟨_, ⟨on, -⟩, -⟩ := rest.cases_head
        · exact .accept (accept.2 ⟨last, Prod.ext (Prod.ext_iff.1 same).1 right⟩)
        · simp only [right, Move.apply] at on; omega
  exact ⟨M, fun w => ⟨(sound · (Nat.zero_le _)), (complete · (Nat.zero_le _))⟩⟩

/-- Starting on the first letter, and not on `⊢`, costs one more state. -/
theorem exists_twoDFA_of_start_on_first_letter {α K : Type} (M : TwoDFA α K) :
    ∃ M' : TwoDFA α (Option K), ∀ w, w ∈ M'.accepts ↔ M.AcceptsFrom w M.start 1 := by
  let M' : TwoDFA α (Option K) :=
    { start := none
      δ := fun
        | none, .leftEnd => .go (some M.start) .right
        | none, _ => .reject
        | some p, σ => (M.δ p σ).subst some .accept .reject
      not_left := fun
        | none, _ => nofun
        | some p, _ => Transition.subst_ne_go (M.not_left p) nofun nofun
      not_right := fun
        | none, _ => nofun
        | some p, _ => Transition.subst_ne_go (M.not_right p) nofun nofun }
  have forth {w p i} (h : M.AcceptsFrom w p i) : M'.AcceptsFrom w (some p) i := by
    induction h with
    | accept h => exact .accept (by simp only [M', h]; rfl)
    | go h _ ih => exact .go (by simp only [M', h]; rfl) ih
  have back {w q i} (h : M'.AcceptsFrom w q i) (p) (hp : q = some p) : M.AcceptsFrom w p i := by
    induction h generalizing p with
    | @accept _ i h | @go _ i _ _ h _ ih =>
      subst hp
      rw [TwoDFA.acceptsFrom_iff]
      cases step : M.δ p (tape w i) <;> simp only [M', step] at h <;> cases h <;> simp_all
  exact ⟨M', fun w => TwoDFA.acceptsFrom_iff.trans ⟨(back · _ rfl), forth⟩⟩

end TwoWayAutomata
