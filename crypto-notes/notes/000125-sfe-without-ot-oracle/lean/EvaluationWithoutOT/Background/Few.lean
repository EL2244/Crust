import Shared.Probability.Basic
import EvaluationWithoutOT.Background.Algorithms

/-! # Sets with few members

Bounds on `Set.encard` by natural numbers, which are used in union bounds and in counting queries. -/

namespace EvaluationWithoutOT
variable {α β : Type} {X Y : Set α} {m n : ℕ}

/-- `X` has at most `n` members. -/
def Few (X : Set α) (n : ℕ) : Prop := X.encard ≤ n

namespace Few

theorem of_le (h : Few X m) (le : m ≤ n) : Few X n := le_trans h (Nat.cast_le.2 le)

theorem mono (h : Few X m) (sub : Y ⊆ X) (le : m ≤ n) : Few Y n := (Set.encard_mono sub).trans (h.of_le le)

theorem finset (F : Finset α) : Few (F : Set α) F.card := (Set.encard_coe_eq_coe_finsetCard F).le

theorem exists_finset (h : Few X n) : ∃ F : Finset α, F.card ≤ n ∧ X = F := by
  lift X to Finset α using Set.finite_of_encard_le_coe h
  exact ⟨X, by simpa [Few] using h, rfl⟩

theorem empty (h : ∀ x, x ∉ X) : Few X n := by simp [Few, Set.eq_empty_of_forall_notMem h]

theorem single (a : α) : Few {a} 1 := (Set.encard_singleton a).le

theorem subsingleton (h : X.Subsingleton) : Few X 1 := Set.encard_le_one_iff_subsingleton.2 h

theorem union (h : Few X m) (h' : Few Y n) : Few (X ∪ Y) (m + n) := (X.encard_union_le Y).trans (add_le_add h h')

theorem image (h : Few X n) (f : α → β) : Few (f '' X) n := (X.encard_image_le f).trans h

theorem bind (h : Few X m) {f : α → Set β} (hf : ∀ x ∈ X, Few (f x) n) : Few {y | ∃ x ∈ X, y ∈ f x} (m * n) := by
  obtain ⟨F, card, rfl⟩ := h.exists_finset
  refine mono (X := ⋃ x ∈ F, f x) ?_ (fun y hy => by simpa using hy) (Nat.mul_le_mul_right n card)
  simpa [Few] using (F.set_encard_biUnion_le f).trans (F.sum_le_card_nsmul _ _ hf)

theorem list (l : List α) : Few {x | x ∈ l} l.length := by
  classical
  exact (finset l.toFinset).mono (by simp) l.toFinset_card_le

theorem bool : Few (Set.univ : Set Bool) 2 := (finset Finset.univ).mono Finset.coe_univ.ge le_rfl

/-- The numbers below `n` with any given property. -/
theorem below (n : ℕ) (P : ℕ → Prop) : Few {a | a < n ∧ P a} n :=
  mono (Set.Nat.encard_range n).le (fun _ => And.left) le_rfl

theorem prefixes {w : List α} (h : w.length ≤ n) : Few {u | u <+: w} (n + 1) :=
  (list w.inits).mono (by simp) (by simpa using h)

/-- The union bound. -/
theorem pr_le (h : Few X n) (μ : Law β) {E : α → β → Prop} {ε : ℝ} (nonneg : 0 ≤ ε) (each : ∀ x ∈ X, μ.pr (E x) ≤ ε) :
    (μ.pr fun b => ∃ x ∈ X, E x b) ≤ n * ε := by
  obtain ⟨F, card, rfl⟩ := h.exists_finset
  exact (μ.pr_exists_mem_le_card_mul F each).trans (by gcongr)

/-- Few functions of the oracle are computed one after another. The others are constant. -/
theorem queryable {Q R : Type} {ok : Set Q} [Nonempty β] (h : Few X m) {g : α → (Q → R) → β}
    (each : ∀ x ∈ X, Queryable ok n (g x)) (rest : ∀ x ∉ X, ∀ O O', g x O = g x O') :
    Queryable ok (m * n) fun O x => g x O := by
  obtain ⟨F, card, rfl⟩ := h.exists_finset
  have inTurn := Queryable.list F.toList fun x hx => each x (Finset.mem_toList.1 hx)
  refine (inTurn.of_determined fun O O' e => funext fun x => ?_).of_le (by rw [F.length_toList]; gcongr)
  by_cases hx : x ∈ F
  exacts [List.map_inj_left.1 e x (Finset.mem_toList.2 hx), rest x hx _ _]

end Few
end EvaluationWithoutOT
