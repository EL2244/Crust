import NoAdvice.Hint.Labels
import NoAdvice.Method.Experiment

/-! # A hard bit, without knowing which

In our puzzles it is hard to find all the hidden bits at once. So some bit is a little hard, and the proof for circuits
takes that bit from many puzzles and XORs them. An algorithm does not know which bit it is. So it takes them all: every
puzzle contributes the bit at an index of its own, drawn at random. A test that is nearly always right about a random
bit is, on most puzzles, right about every bit.

The paper gives each index a group of puzzles instead. Drawing the index has the same effect, and needs only one
test. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Finset

section Combine
variable {I J R Ω : Type} {ν : ℕ}

/-- The labels of the combined puzzle, whose hidden bit `none` is the XOR. The old bits keep the left halves of their
labels. The right halves, corrected by public strings, add up to the label of the XOR. -/
def combinedLabels (φ : R × (I → F2) → I → J ⊕ J → F2) (y : (Fin ν → R × I × (J → F2)) × (Option (Fin ν × I) → F2))
    (o : Option (Fin ν × I)) (t : J) : F2 :=
  o.elim (∑ p, (φ ((y.1 p).1, fun v => y.2 (some (p, v))) (y.1 p).2.1 (.inr t) +
    y.2 (some (p, (y.1 p).2.1)) * (y.1 p).2.2 t)) fun q => φ ((y.1 q.1).1, fun v => y.2 (some (q.1, v))) q.2 (.inl t)

def combinedDraw (draw : Ω → R × (I → F2)) (ω : Fin ν → Ω × I × (J → F2)) :
    (Fin ν → R × I × (J → F2)) × (Option (Fin ν × I) → F2) :=
  (fun p => ((draw (ω p).1).1, (ω p).2),
    fun o => o.elim (∑ p, (draw (ω p).1).2 (ω p).2.1) fun q => (draw (ω q.1).1).2 q.2)

/-- The combined puzzle, made from what the single ones show. The two labels of the XOR differ by Δ. -/
def combine (Δ : J → F2) (w : Fin ν → (R × (I → F2 → J ⊕ J → F2)) × I) :
    (Fin ν → R × I × (J → F2)) × (Option (Fin ν × I) → F2 → J → F2) :=
  (fun p => ((w p).1.1, (w p).2, fun t => (w p).1.2 (w p).2 0 (.inr t) + (w p).1.2 (w p).2 1 (.inr t) + Δ t),
    fun o b t => o.elim (∑ p, (w p).1.2 (w p).2 0 (.inr t) + b * Δ t) fun q => (w q.1).1.2 q.2 b (.inl t))

/-- Independent puzzles combine to a sample of the combined puzzle, whose hidden bit is the XOR of theirs. -/
theorem law_combine [Finite I] [Nonempty I] [Finite J] [Finite Ω] [Nonempty Ω] (φ : R × (I → F2) → I → J ⊕ J → F2)
    (draw : Ω → R × (I → F2)) :
    (law fun ω : (J → F2) × (Fin ν → (Ω × (I → J ⊕ J → F2)) × I) =>
      (combine ω.1 fun p => (puzzle φ draw (ω.2 p).1, (ω.2 p).2), ∑ p, (draw (ω.2 p).1.1).2 (ω.2 p).2 + 0)) =
      law fun ω => (puzzle (combinedLabels (ν := ν) φ) (combinedDraw draw) ω, (combinedDraw draw ω.1).2 none) := by
  let one (Δ : J → F2) : (Ω × (I → J ⊕ J → F2)) × I → (Ω × I × (J → F2)) × (I → J → F2) :=
    fun ω => ((ω.1.1, ω.2, fun t => ω.1.2 ω.2 (.inr t) + Δ t), fun v t => ω.1.2 v (.inl t))
  have each (Δ) : law (one Δ) = unif _ := by
    let σ : (Ω × I × (I → J → F2)) × (I → J → F2) ≃ (Ω × (I → J ⊕ J → F2)) × I :=
      ⟨fun ω => ((ω.1.1, fun v => Sum.elim (ω.2 v) (ω.1.2.2 v)), ω.1.2.1),
        fun ω => ((ω.1.1, ω.2, fun v t => ω.1.2 v (.inr t)), fun v t => ω.1.2 v (.inl t)), fun _ => rfl,
        fun _ => Prod.ext (Prod.ext rfl (funext₂ fun _ t => by cases t <;> rfl)) rfl⟩
    exact (law_equiv σ _).symm.trans (law_pair_unif (Y := fun _ (D : I → J → F2) => D)
      (law_pair_unif (law_id (Ω := Ω)) fun _ => law_pair_unif (law_id (Ω := I)) fun i =>
        (law_comp (law_apply (K := fun _ : I => J → F2) i) (· + Δ)).trans (law_add_right Δ)) fun _ => law_id)
  let τ : (J → F2) × (Fin ν → (Ω × I × (J → F2)) × (I → J → F2)) ≃ (Fin ν → Ω × I × (J → F2)) ×
      (Option (Fin ν × I) → J → F2) := ⟨fun ω => (fun p => (ω.2 p).1, fun o => o.elim ω.1 fun q => (ω.2 q.1).2 q.2),
        fun ω => (ω.2 none, fun p => (ω.1 p, fun v => ω.2 (some (p, v)))), fun _ => rfl,
        fun _ => Prod.ext rfl (funext fun o => by cases o <;> rfl)⟩
  refine Eq.trans (law_congr fun ω => Prod.ext (Prod.ext ?_ ?_) (add_zero _))
    ((law_comp (law_pair_unif law_id fun Δ => law_pi_unif fun _ => each Δ) _).trans (law_equiv τ _))
  · exact funext fun p => Prod.ext rfl (Prod.ext rfl (funext fun t =>
      congrArg (· + ω.1 t) ((by decide : ∀ g c d : F2, g + (0 + c) * d + (g + (1 + c) * d) = d) _ _ _)))
  · funext o b t
    cases o with
    | some q => rfl
    | none =>
      have sums (g c d : Fin ν → F2) (Δ : F2) :
          ∑ p, (g p + (0 + c p) * d p) + b * Δ = ∑ p, (g p + c p * (d p + Δ)) + (b + ∑ p, c p) * Δ := by
        simp only [zero_add, mul_add, sum_add_distrib, ← sum_mul]
        exact (by decide : ∀ g d b c Δ : F2, g + d + b * Δ = g + (d + c * Δ) + (b + c) * Δ) _ _ _ _ _
      exact sums ..

end Combine

section Time
variable {α : Type} {e : α → Unif.Tree} {I J R Ω : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)] [∀ a, Finite (I a)]
  [∀ a, Coded (J a)] [∀ a, Finite (J a)] {ν : α → ℕ}

theorem ptime_combinedLabels {φ : ∀ a, R a × (I a → F2) → I a → J a ⊕ J a → F2} (hν : PTime e ν) (hI : Listed e I)
    (hJ : Listed e J) (hφ : PTime (ext e fun a => R a × (I a → F2)) fun p => φ p.1 p.2) :
    PTime (ext e fun a => (Fin (ν a) → R a × I a × (J a → F2)) × (Option (Fin (ν a) × I a) → F2))
      fun p => combinedLabels (φ p.1) p.2 := by
  unfold combinedLabels
  ptime

theorem ptime_combinedDraw [∀ a, Coded (Ω a)] {draw : ∀ a, Ω a → R a × (I a → F2)} (hν : PTime e ν) (hI : Listed e I)
    (hdraw : PTime (ext e Ω) fun p => draw p.1 p.2) :
    PTime (ext e fun a => Fin (ν a) → Ω a × I a × (J a → F2)) fun p => combinedDraw (draw p.1) p.2 := by
  unfold combinedDraw
  ptime

end Time

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {β I J R Ω : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (R a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Nonempty (I a)] [∀ a, Coded (J a)] [∀ a, Finite (J a)]
  [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]

/-- No algorithm finds all the bits c from X with probability above 1/2. -/
def HardToSolve (e : α → Unif.Tree) (X : ∀ a, Ω a → β a) (c : ∀ a, Ω a → I a → F2) : Prop :=
  ∀ D : Test, ∀ᶠ p in findable (ext e fun _ => Unif.Tree),
    ((unif (Ω p.1)).pr fun ω => ∀ i, D.guess p.2 (X p.1 ω, i) = c p.1 ω i) ≤ 1 / 2

/-- Then a random one of the n bits is guessed wrong with probability at least 1/2n. -/
theorem HardToSolve.random_bit {X : ∀ a, Ω a → β a} {c : ∀ a, Ω a → I a → F2} (h : HardToSolve e X c) : HardToGuess e
    (fun a => 1 - 1 / Fintype.card (I a)) (fun a (ω : Ω a × I a) => (X a ω.1, ω.2)) fun a ω => c a ω.1 ω.2 :=
  .of_pr fun D => .of_eventually ((h D).mono fun ⟨a, s⟩ half => by
    have union := pr_exists_le_card_mul fun ω : Ω a × I a => ¬D.guess s (X a ω.1, ω.2) = c a ω.1 ω.2
    simp only [← not_forall, Law.pr_not] at union
    have wrong := (div_le_iff₀ (Nat.cast_pos.2 (Fintype.card_pos (α := I a)))).2
      (((show (1 / 2 : ℝ) ≤ 1 - _ by dsimp only at half; linarith).trans union).trans_eq (mul_comm ..))
    rw [div_eq_mul_one_div] at wrong
    dsimp only
    linarith)

/-- **One very hard bit** (Lemma 12.1). Combine nE puzzles that are hard to solve. -/
theorem HardToSolve.combined [∀ a, Coded (Ω a)] {φ : ∀ a, R a × (I a → F2) → I a → J a ⊕ J a → F2}
    {draw : ∀ a, Ω a → R a × (I a → F2)} {E : α → ℕ}
    (h : HardToSolve e (fun a => puzzle (φ a) (draw a)) fun a ω => (draw a ω.1).2)
    (small : Negligible e fun a => 1 / 2 ^ E a) (hE : PTime e E) (hI : Listed e I) (hJ : Listed e J) (hΩ : Coins e Ω)
    (hφ : PTime (ext e fun a => R a × (I a → F2)) fun p => φ p.1 p.2) (hdraw : PTime (ext e Ω) fun p => draw p.1 p.2) :
    Unpredictable e (fun a => puzzle (combinedLabels (ν := Fintype.card (I a) * E a) (φ a)) (combinedDraw (draw a)))
      fun a ω => (combinedDraw (draw a) ω.1).2 none := by
  have le (a) : (1 / Fintype.card (I a) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.one_le_cast.2 Fintype.card_pos) (Nat.cast_nonneg _)
  have hν := (PTime.fintypeCard hI).mulNat hE
  have xor := h.random_bit.sum (fun a => ⟨sub_nonneg.2 (le a), sub_le_self _ (by positivity)⟩) hν
    (.prod (by ptime) (.of_listed hI)) (by unfold puzzle labels; ptime)
  exact (xor.image (fun a => pow_nonneg (sub_nonneg.2 (le a)) _) (fun a => combine) (fun _ _ => 0)
    (fun a => law_combine (φ a) (draw a)) (by ptime) (by unfold combine; ptime)).unpredictable (small.mono fun a =>
      one_sub_pow_le_half_pow (le a) (mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).ge _)

end NoAdvice
