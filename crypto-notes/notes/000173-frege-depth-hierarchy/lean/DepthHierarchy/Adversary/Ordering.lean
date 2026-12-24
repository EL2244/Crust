import DepthHierarchy.Formulas.Ordering
import Shared.ProofSystems.Consistency
/-!
# The adversary for the ordering principle (Lemma 11.3(b))

The adversary gives each point a height, and names for some points `b` a lower point `below b`. Asked for a point below one that
has none yet, it takes a point that is not under discussion and moves it down.
-/
namespace DepthHierarchy.OP
open ProofSystems
variable {m : ℕ}

/-- The answers that the adversary gives. The variable `aux b j` says that `below b` is among the first `j` points. -/
def Answer (height : Fin m → ℤ) (below : Fin m → Fin m) : Literal (Var m) → Prop
  | (.precedes a b, v) => v = true ↔ height a < height b
  | (.aux b j, v) => height (below b) < height b ∧ (v = true ↔ (below b).val < j.val)

/-- The two points on which the answer about a variable depends. -/
def points (below : Fin m → Fin m) : Var m → List (Fin m)
  | .precedes a b => [a, b]
  | .aux b _ => [b, below b]

/-- The family `𝓗_m`. -/
def Defended (π : PartialAssignment (Var m)) : Prop := ∃ height below, ∀ l ∈ π, Answer height below l

theorem exists_undiscussed (below : Fin m → Fin m) (b : Fin m) {π : PartialAssignment (Var m)} (short : π.length < m / 2) :
    ∃ p, p ≠ b ∧ ∀ l ∈ π, p ∉ points below l.1 := by
  let discussed := b :: π.flatMap fun l => points below l.1
  have two (v) : (points below v).length = 2 := by cases v <;> rfl
  obtain ⟨p, -, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := .univ) <|
    discussed.toFinset_card_le.trans_lt (by simp [discussed, two]; omega)
  rw [List.mem_toFinset, List.mem_cons, List.mem_flatMap] at fresh
  exact ⟨p, fun e => fresh (.inl e), fun l hl hp => fresh (.inr ⟨l, hl, hp⟩)⟩

theorem Defended.extend {π : PartialAssignment (Var m)} (h : Defended π) (short : π.length < m / 2) (v : Var m) :
    ∃ c, Defended ((v, c) :: π) := by
  obtain ⟨height, below, h⟩ := h
  rcases v with ⟨a, b⟩ | ⟨b, j⟩
  · exact ⟨decide (height a < height b), height, below, List.forall_mem_cons.2 ⟨by simp [Answer], h⟩⟩
  by_cases named : height (below b) < height b
  · exact ⟨decide ((below b).val < j.val), height, below, List.forall_mem_cons.2 ⟨by simp [Answer, named], h⟩⟩
  obtain ⟨p, ne, fresh⟩ := exists_undiscussed below b short
  refine ⟨decide (p.val < j.val), Function.update height p (height b - 1), Function.update below b p,
    List.forall_mem_cons.2 ⟨by simp [Answer, ne.symm], fun l hl => ?_⟩⟩
  have old := h l hl
  have fresh := fresh l hl
  rcases l with ⟨⟨a, a'⟩ | ⟨a, i⟩, c⟩ <;> simp only [points, List.mem_cons, List.not_mem_nil, or_false, not_or] at fresh
  · simpa [Answer, Ne.symm fresh.1, Ne.symm fresh.2] using old
  · have : a ≠ b := fun e => named (e ▸ old.1)
    simpa [Answer, this, Ne.symm fresh.1, Ne.symm fresh.2] using old

theorem Defended.safe {π : PartialAssignment (Var m)} (h : Defended π) (c : Clause m) : ¬π.Falsifies ((OP m).clause c) := by
  obtain ⟨height, below, h⟩ := h
  intro falsified
  have wrong : ∀ j, Answer height below (negate (lit m c j)) := fun j =>
    h _ (falsified _ ((ThreeCNF.mem_clause (τ := OP m)).2 ⟨j, rfl⟩))
  have h₀ := wrong 0
  have h₁ := wrong 1
  have h₂ := wrong 2
  rcases c with a | ⟨a, b, c⟩ | ⟨b, _ | j | _⟩ <;> simp [lit, split, Answer] at h₀ h₁ h₂
  · omega
  · obtain rfl : below b = j := by omega
    omega

/-- **Lemma 11.3(b).** -/
theorem consistent (m : ℕ) : (OP m).toCNF.Consistent (m / 2) := by
  refine ⟨Defended, ⟨fun _ => 0, id, by simp⟩, ?_, ?_, fun π h short => h.extend short, fun π h C hC => ?_⟩
  · rintro π ⟨height, below, h⟩ v ⟨yes, no⟩
    have yes := h _ yes
    have no := h _ no
    cases v <;> simp [Answer] at yes no <;> omega
  · rintro π π' ⟨height, below, h⟩ sub
    exact ⟨height, below, fun l hl => h l (sub hl)⟩
  · obtain ⟨c, rfl⟩ := ThreeCNF.mem_toCNF.1 hC
    exact h.safe c

end DepthHierarchy.OP
