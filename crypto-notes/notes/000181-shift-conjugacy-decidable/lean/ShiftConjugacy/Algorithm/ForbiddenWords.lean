import ShiftConjugacy.EdgeShifts
import Shared.Complexity.Computability.PartrecTypes
/-!
# From forbidden words to a graph

From a list of forbidden words one can compute a graph whose edge shift is conjugate to the given shift. Its vertices
are the windows of some width that exceeds the lengths of the words, and an edge slides the window one place.
-/
namespace ShiftConjugacy.Algorithm
open Complexity
variable {ι : Type} {forbidden : List (List ℕ)} {n w : ℕ}

/-- The symbols of `x` from time `s` to time `s + w`. -/
def windowAt (w : ℕ) (x : ℤ → Fin n) (s : ℤ) (j : Fin (w + 1)) : Fin n := x (s + j)

/-- The window `u` does not begin with a forbidden word, and sliding it one place can give `v`. -/
abbrev Slides (forbidden : List (List ℕ)) (u v : Fin (w + 1) → Fin n) : Prop :=
  (∀ word ∈ forbidden, ¬ ∀ j : Fin (w + 1), j.1 < word.length → word[j.1]? = some (u j).1) ∧
    ∀ j k : Fin (w + 1), j.1 = k.1 + 1 → u j = v k

/-- A sequence avoids the words exactly when its windows form a path. -/
theorem mem_avoiding_iff (short : ∀ word ∈ forbidden, word.length ≤ w) {x : ℤ → Fin n} :
    x ∈ avoiding n forbidden ↔ ∀ s, Slides forbidden (windowAt w x s) (windowAt w x (s + 1)) := by
  have occurs (word) (h : word ∈ forbidden) (s : ℤ) : (∀ j : Fin word.length, (x (s + j)).1 = word[j]) ↔
      ∀ j : Fin (w + 1), j.1 < word.length → word[j.1]? = some (windowAt w x s j).1 :=
    ⟨fun all j hj => by rw [List.getElem?_eq_getElem hj]; exact congrArg some (all ⟨j, hj⟩).symm,
      fun all j => (List.getElem?_eq_some_iff.1 (all ⟨j, by have := short word h; omega⟩ j.2)).2.symm⟩
  exact ⟨fun h s => ⟨fun word mem => (occurs word mem s).not.1 (h word mem s), fun j k e => congrArg x (by omega)⟩,
    fun h word mem s => (occurs word mem s).not.2 ((h s).1 word mem)⟩

section
variable (f : ι ≃ (Fin (w + 1) → Fin n)) {A : Matrix ι ι ℕ}
  (hA : ∀ u v, A u v = if Slides forbidden (f u) (f v) then 1 else 0)
include hA

theorem slides_of_path (y : edgeShift A) (s : ℤ) :
    Slides forbidden (f (y.1 s).src) (f (y.1 (s + 1)).src) ∧ (y.1 s).num = 0 := by
  have edge := (y.2 s).1
  rw [hA, (y.2 s).2] at edge
  split_ifs at edge with h
  exacts [⟨h, by omega⟩, by omega]

/-- The first letters of the vertices on a path spell out all their windows. -/
theorem windowAt_of_path (y : edgeShift A) (s : ℤ) : windowAt w (fun s => f (y.1 s).src 0) s = f (y.1 s).src := by
  funext ⟨j, hj⟩
  induction j generalizing s with
  | zero => simp [windowAt]
  | succ j ih =>
    rw [(slides_of_path f hA y s).1.2 _ ⟨j, by omega⟩ rfl, ← ih]
    exact congrArg (fun s => f (y.1 s).src 0) (by dsimp only; omega)

/-- **A shift of finite type is conjugate to the edge shift of its graph of windows.** -/
theorem conjugate_windowGraph (short : ∀ word ∈ forbidden, word.length ≤ w) :
    Conjugate (avoiding n forbidden) (edgeShift A) := by
  have slides := slides_of_path f hA
  have spells := windowAt_of_path f hA
  let path (x : avoiding n forbidden) : edgeShift A :=
    ⟨fun s => ⟨f.symm (windowAt w x s), f.symm (windowAt w x (s + 1)), 0⟩, fun s => ⟨by
      rw [hA, ite_eq_left (by simpa only [Equiv.apply_symm_apply] using (mem_avoiding_iff short).1 x.2 s)]
      exact one_pos, rfl⟩⟩
  let letters (y : edgeShift A) : avoiding n forbidden :=
    ⟨fun s => f (y.1 s).src 0, (mem_avoiding_iff short).2 fun s => by rw [spells, spells]; exact (slides y s).1⟩
  have letters_path (x) : letters (path x) = x := by simp [letters, path, windowAt]
  have path_letters (y) : path (letters y) = y := Subtype.ext <| funext fun s => by
    simp only [letters, path, spells, Equiv.symm_apply_apply]
    exact Edge.ext rfl (y.2 s).2.symm (slides y s).2.symm
  have blockCode : IsBlockCode path := ⟨w + 1, fun x y i j h => by
    refine Edge.ext (congrArg f.symm (funext fun k => ?_)) (congrArg f.symm (funext fun k => ?_)) rfl
    · exact h _ (abs_le.2 (by omega))
    · simpa only [windowAt, add_assoc] using h (1 + k) (abs_le.2 (by omega))⟩
  exact ⟨⟨path, letters, letters_path, path_letters⟩, blockCode,
    .of_symbols fun _ _ _ _ h => congrArg (fun e : Edge ι => f e.src 0) h⟩

end

/-- **The graph can be computed.** Take the sum of the lengths of the words for `w`, and list all the windows. -/
theorem exists_graph_of_words : ∃ graph : ℕ × List (List ℕ) → Σ N, Mat N, Computable graph ∧
    ∀ input, Conjugate (avoiding input.1 input.2) (edgeShift (graph input).2) := by
  obtain ⟨w, computable_w, short⟩ : ∃ w : ℕ × List (List ℕ) → ℕ, CTime enc w ∧ ∀ x, ∀ word ∈ x.2, word.length ≤ w x :=
    ⟨fun x => (x.2.map fun word => word.length).sum, by computable,
      fun x word h => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)⟩
  obtain ⟨windows, computable_windows, nodup, all⟩ :
      ∃ windows : ∀ x : ℕ × List (List ℕ), List (Fin (w x + 1) → Fin x.1),
        CTime enc windows ∧ (∀ x, (windows x).Nodup) ∧ ∀ x u, u ∈ windows x :=
    ⟨fun x => allOf _, show CListed enc fun x => Fin (w x + 1) → Fin x.1 by computable,
      fun _ => by simp [allOf, sorted], fun _ => mem_allOf⟩
  refine ⟨fun x => ⟨(windows x).length, .of fun i j =>
      if ∃ u v, (windows x)[i.1]? = some u ∧ (windows x)[j.1]? = some v ∧ Slides x.2 u v then 1 else 0⟩,
    TuringComputable.computable (by unfold Slides; computable), fun x => ?_⟩
  have numbering : Function.Bijective (windows x).get :=
    ⟨List.nodup_iff_injective_get.1 (nodup x), fun u => List.get_of_mem (all x u)⟩
  refine conjugate_windowGraph (.ofBijective _ numbering) (fun i j => ?_) (short x)
  exact if_congr (show _ ↔ Slides x.2 (windows x)[i.1] (windows x)[j.1] by simp [Slides]) rfl rfl

/-- So the problem for forbidden words reduces to the problem for graphs. -/
theorem words_reduce_to_graphs :
    (fun input : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) =>
      Conjugate (avoiding input.1.1 input.1.2) (avoiding input.2.1 input.2.2)) ≤₀
    fun input : (Σ n, Mat n) × (Σ m, Mat m) => Conjugate (edgeShift input.1.2) (edgeShift input.2.2) := by
  obtain ⟨graph, computable_graph, conjugate⟩ := exists_graph_of_words
  refine ⟨_, (computable_graph.comp .fst).pair (computable_graph.comp .snd), fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ((conjugate _).symm.trans h).trans (conjugate _)
  · exact ((conjugate _).trans h).trans (conjugate _).symm

end ShiftConjugacy.Algorithm
