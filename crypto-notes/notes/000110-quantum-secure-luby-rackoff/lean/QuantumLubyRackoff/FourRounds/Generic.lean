import QuantumLubyRackoff.Xor
import Shared.Probability.Basic

/-! # Generic hidden words (Definition 12.3)

Each encryption has a right half r and a hidden word b. A rival reading of the real database pairs the entry for f₂ of one
encryption with the entry for f₃ of another, and so it needs a plaintext with another right half. The hidden words are
*generic* if these right halves are new and no rival reading can use one of them more than twice. We show that one more
encryption is unlikely to spoil this. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Finset Function
variable {G : Type} [AddCommGroup G]

/-- For two pairs `i` and `j` of the form (r, b), this is the paper's r_{i,j}. -/
def rival (i j : G × G) : G := i.2 + j.2 + j.1

/-- The conditions (12.2) and (12.3) on a set of pairs (r, b). -/
structure Generic (P : Finset (G × G)) : Prop where
  fresh : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ k ∈ P, rival i j ≠ k.1
  rare : ∀ i ∈ P, ∀ j ∈ P, ∀ i' ∈ P, ∀ j' ∈ P, i ≠ j → i' ≠ j' → i ≠ i' → j ≠ j' → rival i j = rival i' j' → i = j'

theorem Generic.subset {P Q : Finset (G × G)} (h : Generic Q) (sub : P ⊆ Q) : Generic P where
  fresh i hi j hj ne k hk := h.fresh i (sub hi) j (sub hj) ne k (sub hk)
  rare i hi j hj i' hi' j' hj' := h.rare i (sub hi) j (sub hj) i' (sub hi') j' (sub hj')

variable [DecidableEq G]

/-- The hidden word `b` is new, and the words stay generic when the pair (r, b) is added. -/
def Extends (r b : G) (P : Finset (G × G)) : Prop := (∀ i ∈ P, i.2 ≠ b) ∧ Generic (insert (r, b) P)

/-- The right halves that are in use, in the true reading or in a rival one. -/
def taken (r : G) (P : Finset (G × G)) : Finset G := insert r (P.image Prod.fst ∪ image₂ rival P P)

theorem card_taken_le (r : G) (P : Finset (G × G)) : #(taken r P) ≤ #P + #P * #P + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans (add_le_add card_image_le (card_image₂_le _ _ _))))

theorem Generic.extends [Module (ZMod 2) G] {P : Finset (G × G)} (generic : Generic P) {r b : G}
    (old : ∀ i ∈ P, ∀ j ∈ P, rival i j = r → i = j)
    (new : ∀ i ∈ P, ∀ v ∈ taken r P, rival (r, b) i ≠ v ∧ rival i (r, b) ≠ v) : Extends r b P := by
  have half : ∀ k ∈ insert (r, b) P, k.1 ∈ taken r P :=
    (forall_mem_insert _ _ _).2
      ⟨mem_insert_self _ _, fun k hk => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hk))⟩
  have rivals {i j} (hi : i ∈ P) (hj : j ∈ P) : rival i j ∈ taken r P :=
    mem_insert_of_mem (mem_union_right _ (mem_image₂_of_mem hi hj))
  have both {i j} (hi : i ∈ P) (hj : j ∈ P) (h : rival i (r, b) = rival (r, b) j) : i = j := old i hi j hj <| by
    simp only [rival] at h ⊢
    linear_combination (norm := cancel_xor) h
  refine ⟨fun i hi same => (new i hi r (mem_insert_self _ _)).2 (by simp [rival, same]), fun i hi j hj ne k hk => ?_, ?_⟩
  · rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
    · exact absurd rfl ne
    · exact (new j hj _ (half k hk)).1
    · exact (new i hi _ (half k hk)).2
    · rcases mem_insert.1 hk with rfl | hk
      exacts [fun h => ne (old i hi j hj h), generic.fresh i hi j hj ne k hk]
  · simp only [mem_insert]
    rintro i (rfl | hi) j (rfl | hj) i' (rfl | hi') j' (rfl | hj') ne ne' hii' hjj' same <;> try first | rfl | contradiction
    · exact absurd same (new j hj _ (rivals hi' hj')).1
    · exact both hi hj' same
    · exact absurd same (new i hi _ (rivals hi' hj')).2
    · exact absurd same.symm (new j' hj' _ (rivals hi hj)).1
    · exact absurd same.symm (new i' hi' _ (rivals hi hj)).2
    · exact generic.rare i hi j hj i' hi' j' hj' ne ne' hii' hjj' same

/-! ## Each condition fails with probability 1/N -/

variable [Fintype G]

omit [DecidableEq G] in
theorem pr_le_of_determined {E : G → Prop} (c : G) (h : ∀ b, E b → b = c) : (unif G).pr E ≤ 1 / Fintype.card G :=
  (Law.pr_mono _ h).trans_eq (pr_unif_eq c)

variable [Module (ZMod 2) G]

omit [DecidableEq G] in
theorem pr_le_of_xor_eq {X : Type} [Finite X] {E : (X → G) → Prop} (x x' : X) (c : G)
    (h : ∀ f, E f → x' ≠ x ∧ f x + f x' = c) : (unif (X → G)).pr E ≤ 1 / Fintype.card G := by
  classical
  rw [unif_pi, Law.pr_pi_update _ x]
  refine Law.ex_le_const _ fun f => pr_le_of_determined (c + f x') fun b hb => ?_
  obtain ⟨ne, rfl⟩ := h _ hb
  simp [ne]

/-- With uniform hidden words for at most `t` old plaintexts and a new one, genericity is lost with probability O(t³/N).
The paper counts the conditions exactly, as 2t³ + 2t; the rougher count here leads to the same final constants. -/
theorem pr_not_extends (r : G) {s : Finset (G × G)} {t : ℕ} (small : #s ≤ t) :
    ((unif (G × G → G)).ex fun β => (unif G).pr fun b =>
      Generic (s.image fun x => (x.2, β x)) ∧ ¬Extends r b (s.image fun x => (x.2, β x))) ≤
      2 * t * (t + 1) ^ 2 / Fintype.card G := by
  have old : ((unif (G × G → G)).pr fun β => ∃ x ∈ s, ∃ x' ∈ s, x' ≠ x ∧ β x + β x' = r + x'.2) ≤
      t * (t * (1 / Fintype.card G)) :=
    (Law.pr_exists_mem_le_card_mul _ _ fun x _ => Law.pr_exists_mem_le_card_mul _ _ fun x' _ =>
      pr_le_of_xor_eq x x' _ fun _ h => h).trans (by gcongr)
  have new (P : Finset (G × G)) (hP : #P ≤ t) :
      ((unif G).pr fun b => ∃ i ∈ P, ∃ v ∈ taken r P, rival (r, b) i = v ∨ rival i (r, b) = v) ≤
        t * ((t + t * t + 1 : ℕ) * (1 / Fintype.card G + 1 / Fintype.card G)) := by
    have : #(taken r P) ≤ t + t * t + 1 := (card_taken_le r P).trans (by gcongr)
    refine (Law.pr_exists_mem_le_card_mul _ _ fun i _ => Law.pr_exists_mem_le_card_mul _ _ fun v _ =>
      (Law.pr_or_le _ _ _).trans
        (add_le_add (pr_le_of_determined (v + i.2 + i.1) ?_) (pr_le_of_determined (v + i.2 + r) ?_))).trans (by gcongr)
    all_goals
      rintro b rfl
      simp only [rival]
      cancel_xor
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun β good =>
    (Law.pr_mono _ ?_).trans (new (s.image fun x => (x.2, β x)) (card_image_le.trans small))).trans
    ((add_le_add le_rfl old).trans ?_)
  · rintro b ⟨generic, fails⟩
    by_contra avoided
    refine fails (generic.extends ?_ fun i hi v hv => not_or.1 fun h => avoided ⟨i, hi, v, hv, h⟩)
    simp only [forall_mem_image]
    rintro x hx x' hx' rfl
    rw [not_not.1 fun ne : x' ≠ x => good ⟨x, hx, x', hx', ne, by simp [rival]⟩]
  · have : (0 : ℝ) ≤ t ^ 2 / Fintype.card G := by positivity
    push_cast
    linear_combination this

end QuantumLubyRackoff.Four
