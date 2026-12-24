import ScanOrShow
/-! Two more examples: the factor l in Theorem 1(c), and the clause on side data in Found. -/
open Finset
open scoped Classical
noncomputable section
namespace Show
variable {T N V : Type} [Fintype T] [Fintype V]
/-- One tag for the payee and one borne by all: n = s = 1, ρ = 0, l = 2, and the counting test has advantage exactly 1/2. -/
theorem tight_shows_two [Nonempty (Bool ⊕ Unit ↪ T)] :
    let P := kw2 (I := Bool ⊕ Unit) (T := T) (N := N) fun c => {.inl c}
    let x := freshWord.to (fun _ => ()) who
    P.watch = 1 ∧ (∀ s f v q c, (P.tags ((freshWord (V := Unit)).pay s f v q c)).card ≤ 2) ∧ (∀ z, P.onList (x not) z = 0) ∧
      P.found (x id) = 1 ∧ P.adv freshWord (fun _ => ()) who 2 = 1 / 2 := by
  intro P x
  refine ⟨by simp [P, Look.watch, kw2, lister, E_const], fun _ _ _ _ _ => (card_map _).trans_le (@card_le_two _ (_) _ _),
    fun z => (meet ..).trans (by simp [who]),
    Pr_true fun z => ⟨z.1.1 (.inl z.1.2), by simp [P, kw2, lister], mem_map_of_mem _ (@mem_insert_self _ (_) _ _)⟩, ?_⟩
  have a : ∀ z, P.common (freshWord.to (fun _ => ()) who id) (freshWord.to (fun _ => ()) who id) z = 2 := fun z =>
    (meet ..).trans (by simp)
  have b : ∀ z, P.common (freshWord.to (fun _ => ()) who id) (freshWord.to (fun _ => ()) who not) z = 1 := fun z =>
    (meet ..).trans (by rcases z with ⟨⟨_, _ | _⟩, ⟨_, ⟨⟩⟩, _, ⟨⟩⟩ <;>
      exact card_eq_one.2 ⟨.inr (), by ext x; rcases x with (_ | _) | ⟨⟩ <;> simp [who]⟩)
  rw [Look.adv, accept_eq _ fun z => (a z).le, accept_eq _ fun z => (b z).le.trans one_le_two]
  simp only [a, b, E_const]; norm_num
omit [Fintype T] in
/-- Without the clause on side data, the scanner finds every row of its own and lists no tag. -/
theorem needs_calm (F : V → T) (v : V) : let P := scanner (V := V) (T := T) (N := N) fun _ _ => []
    let x : Tx (V × T) N := ({(v, F v)}, ∅)
    (∃ c, P.valid F c ∧ P.But F c x ∧ (P.run F c).1 ≠ (P.run F (P.idle F)).1) ∧ P.list F = ∅ :=
  ⟨⟨fun _ => [({(v, F v)}, ∅)], trivial, fun _ => by simp [scanner], by simp [Payee.run, scanner, Reader.run]⟩, rfl⟩
#print axioms tight_shows_two
#print axioms needs_calm
end Show
