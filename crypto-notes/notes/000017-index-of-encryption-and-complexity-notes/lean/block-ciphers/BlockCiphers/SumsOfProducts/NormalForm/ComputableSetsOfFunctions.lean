import BlockCiphers.SumsOfProducts.NormalForm.ComputableSubspaces
import Foundations.PolyTime.Search.Numbering

/-! `UWord` says that a set of Boolean functions is the range of a family with at most `n` indices that is listed
and evaluated in polynomial time. The bounds add under unions, and every such set is enumerated by a list of length
`n` padded with zeros (`UWord.exists_enum`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u v

variable {α : Type u} {α' : Type v} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω ι K : α → Type} [∀ a, Coded (Ω a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (K a)]

/-- The set consists of the members of a listed family of computed functions with at most `n` indices. -/
def UWord (e : α → Unif.Tree) (n : α → ℕ) (S : ∀ a, Set (Ω a → F2)) : Prop :=
  ∃ (I : α → Type) (_ : ∀ a, Coded (I a)) (_ : ∀ a, Fintype (I a)) (w : ∀ a, I a → Ω a → F2),
    Listed e I ∧ PEval (ext e I) (fun p => w p.1 p.2) ∧ ∀ a, Fintype.card (I a) ≤ n a ∧ S a = Set.range (w a)

variable {n n' k : α → ℕ} {S T : ∀ a, Set (Ω a → F2)}

theorem UWord.range [∀ a, Fintype (ι a)] {w : ∀ a, ι a → Ω a → F2} (hι : Listed e ι)
    (hw : PEval (ext e ι) fun p => w p.1 p.2) (le : ∀ a, Fintype.card (ι a) ≤ n a) :
    UWord e n fun a => Set.range (w a) := ⟨ι, _, _, w, hι, hw, fun a => ⟨le a, rfl⟩⟩
theorem UWord.pull (h : UWord e n S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UWord e' (fun a => n (φ a)) fun a => S (φ a) :=
  let ⟨I, _, _, _, hI, hw, h⟩ := h
  ⟨_, _, _, _, hI.pull φ hφ, hw.pull (fun p : Σ a, I (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map _), fun a => h (φ a)⟩
theorem UWord.mono (h : UWord e n S) (le : ∀ a, n a ≤ n' a) : UWord e n' S :=
  let ⟨_, _, _, _, hI, hw, h⟩ := h
  ⟨_, _, _, _, hI, hw, fun a => ⟨(h a).1.trans (le a), (h a).2⟩⟩
theorem UWord.congr (h : UWord e n S) (eq : ∀ a, T a = S a) : UWord e n T := (funext eq : T = S) ▸ h
theorem UWord.empty : UWord e n fun a => (∅ : Set (Ω a → F2)) :=
  (UWord.range (w := fun _ (i : Empty) => i.elim) (.const _) (PTime.congr (.const 0) fun p => p.1.2.elim)
    (by simp)).congr fun _ => (Set.range_eq_empty _).symm
theorem UWord.union (h : UWord e n S) (h' : UWord e n' T) : UWord e (fun a => n a + n' a) fun a => S a ∪ T a := by
  obtain ⟨I, _, _, w, hI, hw, h⟩ := h
  obtain ⟨I', _, _, w', hI', hw', h'⟩ := h'
  refine (UWord.range (w := fun a => Sum.elim (w a) (w' a)) (hI.sum hI') (hw.sumElim hw') fun a => ?_).congr
    fun a => ?_
  · exact (Fintype.card_sum ..).trans_le (add_le_add (h a).1 (h' a).1)
  · rw [Set.Sum.elim_range, (h a).2, (h' a).2]
theorem UWord.iUnion [∀ a, Fintype (ι a)] {S : ∀ a, ι a → Set (Ω a → F2)} (hι : Listed e ι)
    (h : UWord (ext e ι) (fun p => n p.1) fun p => S p.1 p.2) :
    UWord e (fun a => Fintype.card (ι a) * n a) fun a => ⋃ i, S a i := by
  obtain ⟨I, _, _, w, hI, hw, h⟩ := h
  refine (UWord.range (w := fun a (x : Σ i, I ⟨a, i⟩) => w ⟨a, x.1⟩ x.2) (hι.sigma hI) ?_ fun a => ?_).congr
    fun a => ?_
  · exact hw.pull _ (ptree_ext_sigma (δ := fun a i => I ⟨a, i⟩))
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (h ⟨a, i⟩).1
  · rw [Set.range_sigma_eq_iUnion_range]
    exact Set.iUnion_congr fun i => (h ⟨a, i⟩).2
/-- A set defined only where the condition holds, extended by the empty set elsewhere. -/
theorem UWord.iUnion_prop {c : α → Prop} {S : ∀ a, c a → Set (Ω a → F2)} (hc : PDec e c)
    (h : UWord (sub e c) (fun p => n p.1) fun p => S p.1 p.2) : UWord e n fun a => ⋃ h : c a, S a h := by
  classical
  have one : Listed e fun a => {_u : Unit // c a} := (Listed.const Unit).subtype hc.weaken
  refine ((UWord.iUnion (S := fun a (u : {_u : Unit // c a}) => S a u.2) one
    (h.pull (fun p : Σ a, {_u : Unit // c a} => ⟨p.1, p.2.2⟩) ptree_ext)).mono fun a => ?_).congr fun a => ?_
  · exact (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)).trans (by simp)
  · ext
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, h⟩ => ⟨⟨(), i⟩, h⟩, fun ⟨u, h⟩ => ⟨u.2, h⟩⟩
/-- The set where the condition holds, and the empty set elsewhere. -/
theorem UWord.sep {c : α → Prop} (hc : PDec e c) (h : UWord e n S) : UWord e n fun a => {g ∈ S a | c a} :=
  (UWord.iUnion_prop (S := fun a _ => S a) hc (h.pull _ ptree_sub)).congr fun a => by ext; simp [and_comm]
/-- The set is enumerated by a word of length `n`, filled up with zeros. -/
theorem UWord.exists_enum (h : UWord e n S) (hn : PTime e n) :
    ∃ w : ∀ a, Fin (n a) → Ω a → F2, PEval (ext e fun a => Fin (n a)) (fun p => w p.1 p.2) ∧
      ∀ a, (∀ i, w a i ∈ S a ∨ w a i = 0) ∧ S a ⊆ Set.range (w a) := by
  classical
  obtain ⟨I, _, _, w, hI, hw, h⟩ := h
  obtain ⟨φ, hφ⟩ := hI.exists_embedding (.fin hn) fun a => by simpa using (h a).1
  refine ⟨fun a => Function.extend (φ a) (w a) 0, ?_, fun a => ⟨?_, ?_⟩⟩
  · simp only [PEval] at hw ⊢
    have table := hφ.unlam
    refine PTime.congr (f := fun p : Σ q : Σ a, Fin (n a), Ω q.1 =>
      ∑ i, if φ p.1.1 i = p.1.2 then w p.1.1 i p.2 else 0) (by ptime) ?_
    rintro ⟨⟨a, j⟩, x⟩
    by_cases hj : ∃ i, φ a i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [(φ a).injective.extend_apply]
    · simp [not_exists.1 hj]
  · exact forall_extend (p := fun g => g ∈ S a ∨ g = 0) (φ a).injective (fun i => .inl ((h a).2 ▸ ⟨i, rfl⟩))
      fun _ => .inr rfl
  · rw [(h a).2]
    rintro _ ⟨i, rfl⟩
    exact ⟨φ a i, (φ a).injective.extend_apply ..⟩

end Pke.UNormalForm
