import Shared.Complexity.Computability.PartrecTypes
import Shared.Complexity.Computability.Search
/-!
# Properties that a search can confirm

These are closed under "and", "or", "there exists" and finite "for all". If a property and its negation are both of this
kind, the property is decidable.

The notation is the library's. A program receives its parameter `a` as the code `e a`. Then `CTime e f` says that it can
compute `f a`, and `CDec e p` that it can decide `p a`. The code `ext e β` holds `a` and one more variable.
-/
namespace ShiftConjugacy
open Complexity
variable {α : Type} {e : α → Tree} {p p' : α → Prop} {β : α → Type} [∀ a, Coded (β a)]

/-- `p a` says that some number passes a decidable test. This is `REPred` for parameters that need have no numbering,
such as matrices whose sizes are earlier parameters. -/
def Semidecidable (e : α → Tree) (p : α → Prop) : Prop :=
  ∃ test : α → ℕ → Prop, CDec (ext e fun _ => ℕ) (fun x => test x.1 x.2) ∧ ∀ a, p a ↔ ∃ n, test a n

namespace Semidecidable

theorem congr (h : Semidecidable e p) (iff : ∀ a, p' a ↔ p a) : Semidecidable e p' :=
  h.imp fun _ h => ⟨h.1, fun a => (iff a).trans (h.2 a)⟩

theorem decidable (h : CDec e p) : Semidecidable e p := ⟨fun a _ => p a, by computable, by simp⟩

theorem or (h : Semidecidable e p) (h' : Semidecidable e p') : Semidecidable e fun a => p a ∨ p' a := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  exact ⟨fun a n => t a n ∨ t' a n, by computable, fun a => by simp only [h, h', exists_or]⟩

theorem and (h : Semidecidable e p) (h' : Semidecidable e p') : Semidecidable e fun a => p a ∧ p' a := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  refine ⟨fun a n => (∃ i < n, t a i) ∧ ∃ j < n, t' a j, by computable, fun a => ?_⟩
  simp only [h, h']
  exact ⟨fun ⟨⟨i, hi⟩, j, hj⟩ => ⟨i + j + 1, ⟨i, by omega, hi⟩, j, by omega, hj⟩,
    fun ⟨_, ⟨i, _, hi⟩, j, _, hj⟩ => ⟨⟨i, hi⟩, j, hj⟩⟩

theorem implies (h : CDec e p) (h' : Semidecidable e p') : Semidecidable e fun a => p a → p' a :=
  ((decidable (p := fun a => ¬ p a) (by computable)).or h').congr fun _ => imp_iff_not_or

/-- The last variable may be replaced by a computed value. -/
theorem substitute {γ : α → Type} [∀ a, Coded (γ a)] {q : ∀ a, β a → Prop} {f : ∀ x : Σ a, γ a, β x.1}
    (h : Semidecidable (ext e β) fun x => q x.1 x.2) (hf : CTime (ext e γ) f) :
    Semidecidable (ext e γ) fun x => q x.1 (f x) :=
  let ⟨t, ht, h⟩ := h
  ⟨fun x => t ⟨x.1, f x⟩, ht.along (fun x : Σ _ : Σ a, γ a, ℕ => ⟨⟨x.1.1, f x.1⟩, x.2⟩)
    ((CTree.self.fst.fst.node (CTime.weaken (ι := fun _ => ℕ) hf)).node CTree.self.snd), fun x => h ⟨x.1, f x⟩⟩

theorem exists_nat {q : α → ℕ → Prop} (h : Semidecidable (ext e fun _ => ℕ) fun x => q x.1 x.2) :
    Semidecidable e fun a => ∃ n, q a n := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a n => ∃ i < n, ∃ j < n, t ⟨a, i⟩ j, ?_,
    fun a => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨_, i, _, j, _, hj⟩ => ⟨i, (h ⟨a, i⟩).2 ⟨j, hj⟩⟩⟩⟩
  · exact .bexLT .var <| .bexLT (by computable) <|
      ht.along (fun x : Σ _ : Σ _ : Σ _ : α, ℕ, ℕ, ℕ => ⟨⟨x.1.1.1, x.1.2⟩, x.2⟩)
        ((CTree.self.fst.fst.fst.node CTree.self.fst.snd).node CTree.self.snd)
  · obtain ⟨j, hj⟩ := (h ⟨a, i⟩).1 hi
    exact ⟨i + j + 1, i, by omega, j, by omega, hj⟩

theorem exists_finite [∀ a, Finite (β a)] {q : ∀ a, β a → Prop} (listed : CListed e β)
    (h : Semidecidable (ext e β) fun x => q x.1 x.2) : Semidecidable e fun a => ∃ b, q a b := by
  obtain ⟨t, ht, h⟩ := h
  have swapped : CDec (ext (ext e fun _ => ℕ) fun x => β x.1) fun x => t ⟨x.1.1, x.2⟩ x.1.2 :=
    ht.pull (fun x : Σ x : Σ _ : α, ℕ, β x.1 => ⟨⟨x.1.1, x.2⟩, x.1.2⟩) ptree_ext_swap
  exact ⟨fun a n => ∃ b, t ⟨a, b⟩ n, by clear ht; computable,
    fun a => (exists_congr fun b => h ⟨a, b⟩).trans exists_comm⟩

/-- Finitely many searches have all succeeded by some common time. -/
theorem forall_finite [∀ a, Finite (β a)] {q : ∀ a, β a → Prop} (listed : CListed e β)
    (h : Semidecidable (ext e β) fun x => q x.1 x.2) : Semidecidable e fun a => ∀ b, q a b := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', iff⟩ : ∃ t' : _ → ℕ → Prop, CDec (ext (ext e β) fun _ => ℕ) (fun x => t' x.1 x.2) ∧
      ∀ x n, t' x n ↔ ∃ i < n, t x i :=
    ⟨fun x n => ∃ i < n, t x i, by computable, fun _ _ => .rfl⟩
  have swapped : CDec (ext (ext e fun _ => ℕ) fun x => β x.1) fun x => t' ⟨x.1.1, x.2⟩ x.1.2 :=
    ht'.pull (fun x : Σ x : Σ _ : α, ℕ, β x.1 => ⟨⟨x.1.1, x.2⟩, x.1.2⟩) ptree_ext_swap
  refine ⟨fun a n => ∀ b, t' ⟨a, b⟩ n, by clear ht ht'; computable, fun a => ?_⟩
  simp only [iff]
  refine ⟨fun all => (Filter.eventually_all.2 fun b => ?_).exists (f := Filter.atTop),
    fun ⟨_, all⟩ b => (h ⟨a, b⟩).2 ((all b).imp fun _ => And.right)⟩
  obtain ⟨i, hi⟩ := (h ⟨a, b⟩).1 (all b)
  exact (Filter.eventually_gt_atTop i).mono fun _ lt => ⟨i, lt, hi⟩

/-- A search through a type that can be listed. -/
theorem search {γ : Type} [Coded γ] [listable : Listable γ] {q : α → γ → Prop}
    (h : CDec (ext e fun _ => γ) fun x => q x.1 x.2) : Semidecidable e fun a => ∃ c, q a c := by
  obtain ⟨u, hu, onto⟩ := listable
  exact ⟨fun a n => q a (u n), by computable, fun _ => onto.exists⟩

variable [Coded α] [Primcodable α] [ComputablyCoded α]

theorem rePred : Semidecidable enc p → REPred p := fun ⟨t, ht, h⟩ => rePred_iff_isEnumerable.2 <|
  isEnumerable_iff.2 ⟨{x | t x.1 x.2}, (ht.along (fun x : α × ℕ => ⟨x.1, x.2⟩) .self).isDecidable, h⟩

/-- **Post's theorem.** Run the two searches side by side. -/
theorem computablePred (yes : Semidecidable enc p) (no : Semidecidable enc fun a => ¬ p a) : ComputablePred p :=
  ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.rePred, no.rePred⟩

end Semidecidable
end ShiftConjugacy
