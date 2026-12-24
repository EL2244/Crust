import PathHiding.Definitions.Scheme
import PathHiding.Trees.Basic
import Shared.Complexity.Bits.Projection

/-!
# The sender's words

The input of a step is the old word without its first bit (`word_eq_cons`), and also the new word without its last block
(`word_succ`). That is why the step's program can walk towards both words as it reads (`walk_step`).
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {N d : ℕ}

theorem drop_ofFn (z : Str d) (i : Fin d) : (List.ofFn z).drop i = z i :: (List.ofFn z).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (i := i) (by simp), List.getElem_ofFn]

theorem ofFn_toLeaf {p : List F2} (h : p.length = d) : List.ofFn (toLeaf d p) = p :=
  List.ext_getElem (by simp [h]) fun i _ lt => by simp [toLeaf, lt]

/-- The first `i` blocks are the same. -/
def SameBefore (i : ℕ) (y y' : Blocks N) : Prop := ∀ l : Fin (3 * N), l.val < i → y l = y' l

/-- The length of the word after `i` steps. -/
def wordLength (N i : ℕ) : ℕ := 3 * N - i + i * N

section
variable (x : Secret N) (y : Blocks N)

/-- The word after `i` steps, as a leaf of the tree of key number `i`. -/
def wordLeaf (i : ℕ) : Str (wordLength N i) := toLeaf _ (word x y i)

theorem concat_succ {i : ℕ} (hi : i < 3 * N) : concat y (i + 1) = concat y i ++ List.ofFn (y ⟨i, hi⟩) := by
  rw [concat, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, List.flatMap_singleton,
    List.getElem_ofFn, concat]

theorem length_concat {i : ℕ} (hi : i ≤ 3 * N) : (concat y i).length = i * N := by
  induction i with
  | zero => simp [concat]
  | succ i ih => rw [concat_succ y hi, List.length_append, ih (by omega), List.length_ofFn, Nat.succ_mul]

theorem ofFn_wordLeaf (j : Fin (3 * N + 1)) : List.ofFn (wordLeaf x y j) = word x y j :=
  ofFn_toLeaf (by simp [word, wordLength, length_concat y j.is_le])

theorem ofFn_overlap (i : Fin (3 * N)) : List.ofFn (overlap x y i) = (List.ofFn x).drop (i + 1) ++ concat y i := by
  rw [overlap, word, drop_ofFn, List.cons_append, List.tail_cons]
  exact ofFn_toLeaf (by simp [stepDepth, length_concat y i.2.le])

theorem ofFn_lastWord : List.ofFn (Scheme.lastWord y) = concat y (3 * N) := ofFn_toLeaf (length_concat y le_rfl)

theorem word_zero : word x y 0 = List.ofFn x := by simp [word, concat]

theorem word_eq_cons (i : Fin (3 * N)) : word x y i = x i :: List.ofFn (overlap x y i) := by
  rw [ofFn_overlap, word, drop_ofFn, List.cons_append]

theorem word_succ (i : Fin (3 * N)) : word x y (i + 1) = List.ofFn (overlap x y i) ++ List.ofFn (y i) := by
  rw [ofFn_overlap, word, concat_succ y i.2, List.append_assoc]

theorem word_last : word x y (3 * N) = List.ofFn (Scheme.lastWord y) := by
  rw [ofFn_lastWord, word, List.drop_of_length_le List.length_ofFn.le, List.nil_append]

end

/-! ## A word depends on the blocks so far, and determines them -/

section
variable {i : ℕ} {y y' : Blocks N}

theorem SameBefore.word (h : SameBefore i y y') (x : Secret N) : word x y i = word x y' i := by
  have blocks : (List.ofFn y).take i = (List.ofFn y').take i := List.ext_getElem (by simp) fun l lt _ => by
    simp only [List.getElem_take, List.getElem_ofFn]
    exact h _ (lt.trans_le (List.length_take_le ..))
  simp only [PathHiding.word, concat, blocks]

theorem SameBefore.overlap (h : SameBefore i y y') (x : Secret N) : overlap x y i = overlap x y' i := by
  simp only [PathHiding.overlap, h.word x]

theorem sameBefore_of_concat (hi : i ≤ 3 * N) (h : concat y i = concat y' i) : SameBefore i y y' := by
  induction i with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ i ih =>
    rw [concat_succ y hi, concat_succ y' hi] at h
    obtain ⟨earlier, last⟩ := List.append_inj' h (by simp)
    rintro ⟨l, hl⟩ lt
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    exacts [ih (by omega) earlier _ lt, List.ofFn_injective last]

theorem lastWord_injective : Function.Injective (Scheme.lastWord (N := N)) := fun y y' h =>
  funext fun l => sameBefore_of_concat le_rfl (by rw [← ofFn_lastWord, h, ofFn_lastWord]) l l.2

end

/-! ## Each bit of a word is a constant or a bit of a block -/

theorem isProj_letter (x : Secret N) (i n : ℕ) : IsProj fun y : Blocks N => (word x y i).getD n 0 := by
  obtain ⟨letters, spell⟩ : ∃ letters : List (F2 ⊕ Fin (3 * N) × Fin N), ∀ y : Blocks N,
      word x y i = letters.map (Sum.elim (fun c => c) fun p => y p.1 p.2) := by
    refine ⟨((List.ofFn x).drop i).map .inl ++
      ((List.finRange (3 * N)).take i).flatMap fun l => List.ofFn fun t : Fin N => .inr (l, t), fun y => ?_⟩
    simp only [word, concat, List.map_append, List.map_map, List.map_flatMap, List.map_ofFn, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, List.map_id']
    rw [List.ofFn_eq_map (f := y), ← List.map_take, List.flatMap_map]
  simp only [spell, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases letters[n]? with _ | c | p
  exacts [IsProj.const (0 : F2), IsProj.const c, (IsProj.apply p.2).comp (IsProj.apply p.1)]

theorem isProj_wordLeaf (x : Secret N) (i : ℕ) : IsProj fun y : Blocks N => wordLeaf x y i :=
  .pi fun n => isProj_letter x i n

theorem isProj_overlap (x : Secret N) (i : ℕ) : IsProj fun y : Blocks N => overlap x y i := .pi fun n => by
  simpa only [overlap, toLeaf, List.getD_eq_getElem?_getD, List.getElem?_tail] using isProj_letter x i (n + 1)

theorem isProj_lastWord : IsProj fun y : Blocks N => Scheme.lastWord y := .pi fun n => by
  have letter := isProj_letter (0 : Secret N) (3 * N) n
  simp only [word_last, ofFn_lastWord] at letter
  exact letter

/-! ## Words that leave a path -/

/-- The words have different bits at some position. -/
def Differ : List F2 → List F2 → Prop
  | b :: p, c :: w => b = c → Differ p w
  | _, _ => False

theorem Differ.append_left {p w : List F2} (h : Differ p w) (u : List F2) : Differ (u ++ p) (u ++ w) := by
  induction u with
  | nil => exact h
  | cons b u ih => exact fun _ => ih

theorem Differ.branchesOff {p : List F2} {z : Str d} (h : Differ p (List.ofFn z)) : BranchesOff p z := by
  induction d generalizing p with
  | zero => simp [Differ] at h
  | succ d ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [Differ] at h
    rw [List.ofFn_succ, Differ] at h
    by_cases head : b = z 0
    · obtain ⟨i, q, rfl⟩ := ih (h head)
      exact ⟨i.succ, q, by simp [sibling, head]⟩
    · exact ⟨0, p, by simp [sibling, F2.add_one_eq_of_ne head]⟩

theorem BranchesOff.differ_append {p : List F2} {z : Str d} (h : BranchesOff p z) (w : List F2) :
    Differ p (List.ofFn z ++ w) := by
  obtain ⟨i, q, rfl⟩ := h
  have here : Differ ([z i + 1] ++ q) ((List.ofFn z).drop i ++ w) := by
    rw [drop_ofFn]
    exact fun eq => absurd eq (succ_ne_self _)
  have := here.append_left ((List.ofFn z).take i)
  rwa [← List.append_assoc, ← List.append_assoc, List.take_append_drop] at this

theorem BranchesOff.differ {p : List F2} {z : Str d} (h : BranchesOff p z) : Differ p (List.ofFn z) := by
  simpa only [List.append_nil] using h.differ_append []

/-! ## The programs walk down the trees of their keys -/

namespace Generators
variable (G : Generators N)

theorem walk_step (i : Fin (3 * N)) (a : StepState N) (p : List F2) :
    (G.step i).walk a p = (fun c => G.tree.walk (a.1 c) p, G.tree.walk a.2 p) := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => exact ih ((G.step i).next a b)

theorem walk_start (a : StartState N) (p : List F2) :
    G.start.walk a p = (p.foldl shiftIn a.1, G.tree.walk a.2.1 p, G.tree.walk a.2.2.1 p, a.2.2.2) := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => exact ih (G.start.next a b)

end Generators
end PathHiding
