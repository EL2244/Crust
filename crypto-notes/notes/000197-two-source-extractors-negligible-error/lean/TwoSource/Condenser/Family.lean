import TwoSource.Condenser.Circuit
import TwoSource.NorCircuits.Conjunctions

/-!
# One family of events for every second input (Section 11.3)

A vote is named by its source, its two seeds and its two advice strings, with no need to know which second input they
came from. A bad subtree is named by its source, its height, its position and its place in the list of bad labels. The
family `𝓕` consists of the short conjunctions of these events and their negations.
-/

noncomputable section

namespace TwoSource.Elections.Guarantees

variable {Ω ι α Label Seed Advice β : Type} [Fintype Seed] [Nonempty Seed] [Fintype Advice] [Fintype β] [Nonempty β]
  {E : Elections α Label Seed Advice β} {m u L : ℕ} (G : E.Guarantees m u L)

/-- The events that have short names: the votes, and the values of the bad subtrees. -/
inductive Named (B₀ : Seed → Prop) (X : ι → Ω → α) : (Ω → Prop) → Prop
  | vote (i : ι) (seed seed' : Seed) (a a' : Advice) :
    Named B₀ X fun ω => E.extract (X i ω) seed a = E.extract (X i ω) seed' a'
  | subtree (i : ι) {j pos : ℕ} {f : Label} : j < E.h → pos < m * E.W ^ (2 * E.h + 1) → G.BadLabel B₀ (j + 1) f →
    Named B₀ X fun ω => E.value (X i ω) (2 * j + 2) pos f

variable {G} {B₀ : Seed → Prop} {X : ι → Ω → α}

theorem few_named [Fintype ι] (few : Fintype.card ι ≤ u) (rare : (unif Seed).pr B₀ ≤ u * G.ε) :
    AtMost (2 * (2 ^ G.κ) ^ 5) (G.Named B₀ X) := by
  obtain ⟨sources, seeds, advice, levels, positions⟩ := G.short_names
  replace sources := atMost_card (few.trans sources)
  have votes := sources.bind fun i _ => (atMost_card seeds).bind fun seed _ => (atMost_card seeds).bind fun seed' _ =>
    (atMost_card advice).bind fun a _ => (atMost_card advice).image fun a' ω =>
      E.extract (X i ω) seed a = E.extract (X i ω) seed' a'
  have subtrees := sources.bind fun i _ => ((atMost_lt _).mono levels).bind fun j hj =>
    ((atMost_lt _).mono positions).bind fun pos _ => (G.badLabels_named rare (j := j + 1) hj).image fun f ω =>
      E.value (X i ω) (2 * j + 2) pos f
  refine ((votes.or subtrees).subset fun F named => ?_).mono ?_
  · cases named with
    | vote i seed seed' a a' => exact .inl ⟨i, trivial, seed, trivial, seed', trivial, a, trivial, a', trivial, rfl⟩
    | subtree i hj inside bad => exact .inr ⟨i, trivial, _, hj, _, inside, _, bad, rfl⟩
  · have := Nat.pow_le_pow_right (Nat.two_pow_pos G.κ) (show 4 ≤ 5 by norm_num)
    generalize 2 ^ G.κ = K at this ⊢
    linarith

/-- Whatever the second inputs are, every literal of the circuit is a named event or the negation of one. -/
theorem literal_named {Y : Finset Label} {F : Ω → Prop} (literal : F ∈ (G.circuit B₀ X Y).literals (2 * E.h + 1)) :
    G.Named B₀ X F ∨ ∃ F', G.Named B₀ X F' ∧ (fun ω => ¬F' ω) = F := by
  obtain ⟨v, -, rfl⟩ | ⟨i, hi, v, hv, c, hc, bad, rfl⟩ := literal
  · exact .inl (.vote ..)
  refine .inr ⟨(G.circuit B₀ X Y).value i c, ?_, rfl⟩
  obtain ⟨a, ha, rfl⟩ := mem_children.1 hc
  replace ha := ha.trans_le (G.arity_le _)
  obtain ⟨j, rfl | ⟨hj, rfl | rfl⟩⟩ : ∃ j, i = 0 ∨ j < E.h ∧ (i = 2 * j + 1 ∨ i = 2 * j + 2) := ⟨(i - 1) / 2, by omega⟩
  · exact .vote ..
  · exact (not_exceptional_odd hj hv ha (.inl bad)).elim
  · have occurs := hv.1.child ha
    exact .subtree _ hj (occurs.pos_lt G.W_pos) ((badInput_even hj).1 (not_not.1 (not_and.1 bad occurs)))

/-- The family `𝓕` is small, and is chosen before the second inputs `Y`. -/
theorem exists_family [Fintype ι] (few : Fintype.card ι ≤ u) (rare : (unif Seed).pr B₀ ≤ u * G.ε) :
    ∃ 𝓕 : Finset (Ω → Prop), 𝓕.card ≤ 2 ^ L ∧
      ∀ Y, conjunctions ((G.circuit B₀ X Y).literals (2 * E.h + 1)) (E.W * G.t) ⊆ 𝓕 := by
  have named := few_named (X := X) few rare
  obtain ⟨𝓛, card, mem⟩ := (named.or (named.image fun F ω => ¬F ω)).exists_finset
  obtain ⟨𝓕, small, contains⟩ := few_conjunctions 𝓛 (E.W * G.t)
  refine ⟨𝓕, ?_, fun Y => (conjunctions_mono (fun F hF => (mem F).1 (literal_named hF)) le_rfl).trans contains⟩
  have names : 𝓛.card + 1 ≤ 2 ^ (8 * G.κ) := by
    have two : 2 ^ 1 ≤ 2 ^ G.κ := Nat.pow_le_pow_right Nat.two_pos G.κ_pos
    have pos : 0 < (2 ^ G.κ) ^ 5 := by positivity
    calc 𝓛.card + 1 ≤ 2 ^ 3 * (2 ^ G.κ) ^ 5 := by omega
      _ ≤ (2 ^ G.κ) ^ 3 * (2 ^ G.κ) ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 3)
      _ = 2 ^ (8 * G.κ) := by rw [← pow_add, ← pow_mul']
  calc 𝓕.card ≤ (2 ^ (8 * G.κ)) ^ (E.W * G.t) := small.trans (Nat.pow_le_pow_left names _)
    _ ≤ 2 ^ L := (pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right Nat.two_pos G.L_ge)

end TwoSource.Elections.Guarantees
