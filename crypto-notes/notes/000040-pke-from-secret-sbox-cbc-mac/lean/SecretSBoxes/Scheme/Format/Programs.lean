import SecretSBoxes.Scheme.Format.Formulas
import Bridges.ThreeXors.Probability
import ThreeXors.Definitions.GeneralTheorem

/-! # A formula is an algebraic branching program

A program that has a node `g` gets the node `g * f` at the price of one further node for each leaf and each sum of the
formula `f`. -/

noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography

variable {m s t d : ℕ}

/-! ## Affine forms -/

theorem xor_eq_sum : ∀ (n : ℕ) (g : Fin n → F2), @Eq F2 (ThreeXors.sum n g) (∑ j, g j)
  | 0, g => by rw [Fin.sum_univ_zero]; exact Fin.foldl_zero ..
  | n + 1, g => by rw [Fin.sum_univ_castSucc, ← xor_eq_sum n]; exact Fin.foldl_succ_last ..

/-- The string `x`, followed by the constant 1. -/
def withOne (x : Str m) : Str (m + 1) := Fin.snoc x 1

theorem snoc_eq_withOne (x : Str m) : ThreeXors.snoc x 1 = withOne x := Bridges.snoc_eq x 1

theorem affine_eq (c : Str (m + 1)) (x : Str m) : @Eq F2 (ThreeXors.affine c x) (c ⬝ᵥ withOne x) :=
  snoc_eq_withOne x ▸ xor_eq_sum _ fun j => c j * ThreeXors.snoc x 1 j

/-- Input bits and constants are affine forms. -/
theorem exists_form {f : Str m → F2} (h : f ∈ inputs (Str m)) : ∃ c, ∀ x, f x = c ⬝ᵥ withOne x := by
  rcases h with ⟨⟨i, _⟩, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨Pi.single i.castSucc 1, fun x => show x i = _ by simp [withOne]⟩
  · exact ⟨Pi.single (Fin.last m) c, fun x => by simp [withOne]⟩

/-! ## Programs -/

/-- The function at the node `u` of the program `A`. -/
def node (A : ℕ → ℕ → Str (m + 1)) (s : ℕ) (u : Fin (s + 1)) (x : Str m) : F2 := ThreeXors.nodes A x s u

theorem node_castSucc (A : ℕ → ℕ → Str (m + 1)) (u : Fin (s + 1)) : node A (s + 1) u.castSucc = node A s u :=
  funext fun _ => dite_eq_left u.2

theorem node_last (A : ℕ → ℕ → Str (m + 1)) (x : Str m) :
    node A (s + 1) (Fin.last _) x = ∑ u, node A s u x * A u s ⬝ᵥ withOne x := by
  simp only [← affine_eq]
  exact Eq.trans (dite_eq_right (Nat.lt_irrefl _)) (xor_eq_sum ..)

/-- A program can be extended by a node that combines two old ones. -/
theorem exists_next_node (A : ℕ → ℕ → Str (m + 1)) (u v : Fin (s + 1)) {a b : Str m → F2} (ha : a ∈ inputs (Str m))
    (hb : b ∈ inputs (Str m)) :
    ∃ A', node A' s = node A s ∧ node A' (s + 1) (Fin.last _) = node A s u * a + node A s v * b := by
  obtain ⟨ca, ha⟩ := exists_form ha
  obtain ⟨cb, hb⟩ := exists_form hb
  let A' (i t : ℕ) := if t = s then (if i = u then ca else 0) + (if i = v then cb else 0) else A i t
  have earlier (x : Str m) : ∀ t ≤ s, ThreeXors.nodes A' x t = ThreeXors.nodes A x t := fun t => by
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro le
      have same (i : ℕ) : A' i t = A i t := ite_eq_right (by omega)
      simp only [ThreeXors.nodes, ih (by omega), same]
  have old : node A' s = node A s := funext₂ fun u x => congrFun (earlier x s le_rfl) u
  refine ⟨A', old, funext fun x => ?_⟩
  have weight (p : Prop) [Decidable p] (c : Str (m + 1)) :
      (if p then c else 0) ⬝ᵥ withOne x = if p then c ⬝ᵥ withOne x else 0 := by split_ifs <;> simp
  rw [node_last, old]
  simp [A', add_dotProduct, weight, mul_add, Finset.sum_add_distrib, Fin.val_inj, ha, hb]

/-- All functions in `N` are nodes of one program of size `s`. -/
def AreNodes (s : ℕ) (N : Set (Str m → F2)) : Prop := ∃ A, N ⊆ Set.range (node A s)

namespace AreNodes
variable {N N' : Set (Str m → F2)} {f g g' a b : Str m → F2}

theorem subset (h : AreNodes s N) (sub : N' ⊆ N) : AreNodes s N' := h.imp fun _ => sub.trans

theorem step (h : AreNodes s N) (hg : g ∈ N) (hg' : g' ∈ N) (ha : a ∈ inputs (Str m)) (hb : b ∈ inputs (Str m))
    (e : ∀ x, f x = g x * a x + g' x * b x) : AreNodes (s + 1) (insert f N) := by
  obtain ⟨A, h⟩ := h
  obtain ⟨u, rfl⟩ := h hg
  obtain ⟨v, rfl⟩ := h hg'
  obtain ⟨A', old, new⟩ := exists_next_node A u v ha hb
  refine ⟨A', Set.insert_subset ⟨_, new.trans (funext e).symm⟩ fun g hg => ?_⟩
  obtain ⟨u, rfl⟩ := h hg
  exact ⟨u.castSucc, by rw [node_castSucc, old]⟩

theorem mono (h : AreNodes s N) (hg : g ∈ N) (le : s ≤ t) : AreNodes t N := by
  induction t, le using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    exact (ih.step hg hg (const_mem_inputs 0) (const_mem_inputs 0) fun _ => rfl).subset (Set.subset_insert _ _)

theorem hasProgram (h : AreNodes s N) (hf : f ∈ N) : ThreeXors.HasProgram (m := m) f (s + 1) := by
  obtain ⟨A, h⟩ := h
  obtain ⟨u, rfl⟩ := h hf
  obtain ⟨A', -, new⟩ := exists_next_node A u u (const_mem_inputs 1) (const_mem_inputs 0)
  exact ⟨A', fun (x : Str m) => show node A s u x = node A' (s + 1) (Fin.last _) x by simp [new]⟩

theorem mul_formula (hf : HasFormula f t d) (h : AreNodes s N) (hg : g ∈ N) :
    ∃ s' < s + 2 * t, AreNodes s' (insert (g * f) N) := by
  induction hf generalizing s N g with
  | input hf => exact ⟨s + 1, by omega, h.step hg hg hf (const_mem_inputs 0) fun x => by simp⟩
  | add _ _ first second =>
    obtain ⟨s₁, _, h₁⟩ := first h hg
    obtain ⟨s₂, _, h₂⟩ := second h₁ (.inr hg)
    refine ⟨s₂ + 1, by omega, (h₂.step (.inr (.inl rfl)) (.inl rfl) (const_mem_inputs 1) (const_mem_inputs 1)
      fun x => ?_).subset (Set.insert_subset_insert fun _ h => .inr (.inr h))⟩
    simp [mul_add]
  | mul _ _ first second =>
    obtain ⟨s₁, _, h₁⟩ := first h hg
    obtain ⟨s₂, _, h₂⟩ := second h₁ (.inl rfl)
    rw [mul_assoc] at h₂
    exact ⟨s₂, by omega, h₂.subset (Set.insert_subset_insert (Set.subset_insert _ _))⟩
  | mono _ _ _ ih =>
    obtain ⟨s₁, _, h₁⟩ := ih h hg
    exact ⟨s₁, by omega, h₁⟩

end AreNodes

theorem HasFormula.hasProgram {f : Str m → F2} (hf : HasFormula f s d) (size : 2 * s ≤ t) :
    ThreeXors.HasProgram (m := m) f t := by
  have source : AreNodes 0 {(1 : Str m → F2)} := ⟨0, Set.singleton_subset_iff.2 ⟨0, rfl⟩⟩
  obtain ⟨s', _, h⟩ := source.mul_formula hf rfl
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [one_mul] at h
  exact (h.mono (.inl rfl) (by omega)).hasProgram (.inl rfl)

end SecretSBoxes.Scheme
