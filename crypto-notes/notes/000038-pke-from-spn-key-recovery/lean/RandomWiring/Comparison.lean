import RandomWiring.Comparison.Nodes
import RandomWiring.Gadget.Defs

/-!
# A cycle compares a word with zero (Lemma 11.2)

A word `u` enters a double path at the source, and a bit `B` selects the words at its other off-path inputs. These words
can be chosen so that the two contributions of `u` cancel at the exit port, and so that `B` shows at the other off-path
outputs if and only if `u ≠ 0`.

The source and the sink are set up directly. The two paths between them are long enough to turn whatever the source
sends into whatever the sink needs.

The paper gives an explicit length, and makes the word at the exit port equal to `B`. We need only that some length
suffices, and that this word does not depend on `u`.
-/

noncomputable section
namespace RandomWiring
open Complexity Equiv Equiv.Perm

variable {F : Type} [Words F] {a h : ℕ} {W : Wiring a h} {route : Route a}

/-- The column of the source and the number of its entry port. -/
def DoublePath.entry (path : DoublePath W route) : Position a h := (path.column 0 0, path.first)

/-- The column of the sink and the number of its exit port. -/
def DoublePath.exit (path : DoublePath W route) : Position a h := (path.column 0 path.length, path.first)

/-- Consistent codewords on a double path that compare `u` with zero. The wire at position `v` has the key word
`key v`. -/
structure Comparison (S : Perm F) (M : Matrix (Fin a) (Fin a) F) (path : DoublePath W route)
    (key : Position a h → F) where
  /-- The inputs of the node in column `y`, for the bit `B` and the word `u`. -/
  inputs : Fin h → F2 → F → Fin a → F
  wire : ∀ y j, path.Uses y (.inl j) → ∀ B u,
    inputs y B u j = S (M.mulVec (inputs (W (y, j)).1 B u) (W (y, j)).2 + key (W (y, j)))
  entry : ∀ B u, inputs path.entry.1 B u path.entry.2 = u
  /-- Off the paths, `u` enters only at the entry port, and for `u = 0` the bit `B` leaves only at the exit port. -/
  confined : ∀ p k, k ≤ path.length → ∀ y, y = path.column p k →
    Confined M {j | path.Uses y (.inl j) ∨ (y, j) = path.entry}
      {i | path.Uses y (.inr i) ∨ (y, i) = path.exit} (inputs y)
  /-- The exit port does not depend on `u`. -/
  exit : ∀ B u, M.mulVec (inputs path.exit.1 B u) path.exit.2 = M.mulVec (inputs path.exit.1 B 0) path.exit.2
  /-- If `u ≠ 0`, then `B` shows at the other outputs of the sink. -/
  shows : ∀ i, i ≠ path.exit.2 → ∀ u,
    M.mulVec (inputs path.exit.1 1 u) i = M.mulVec (inputs path.exit.1 0 u) i → u = 0

variable {S : Perm F} {M : Matrix (Fin a) (Fin a) F}

theorem Confined.mono {J J' I I' : Set (Fin a)} {z : F2 → F → Fin a → F} (confined : Confined M J I z) (hJ : J ⊆ J')
    (hI : I ⊆ I') : Confined M J' I' z :=
  ⟨fun j off => confined.input j fun mem => off (hJ mem), fun i off => confined.output i fun mem => off (hI mem)⟩

/-- Data for the source, the sink and the nodes in between can be indexed by the columns. -/
theorem DoublePath.exists_glued (path : DoublePath W route) {α : Type} (source sink : α) (inner : Fin 2 → ℕ → α) :
    ∃ f : Fin h → α, (∀ p, f (path.column p 0) = source) ∧ (∀ p, f (path.column p path.length) = sink) ∧
      ∀ p k, 0 < k → k < path.length → f (path.column p k) = inner p k := by
  let column (n : Fin 2 × Fin (path.length + 1)) := path.column n.1 n.2
  let data (n : Fin 2 × Fin (path.length + 1)) :=
    if n.2.val = 0 then source else if n.2.val = path.length then sink else inner n.1 n.2
  have consistent : Function.FactorsThrough data column := by
    rintro ⟨p, k⟩ ⟨p', k'⟩ same
    have := (path.column_eq_iff p p' k k' (by omega) (by omega)).1 same
    simp only [data]
    grind
  have glued (p k) (le : k ≤ path.length) := consistent.extend_apply (fun _ => source) (p, ⟨k, by omega⟩)
  have long := path.long
  exact ⟨_, fun p => (glued p 0 (by omega)).trans (ite_eq_left rfl),
    fun p => (glued p _ le_rfl).trans ((ite_eq_right (by dsimp only; omega)).trans (ite_eq_left rfl)),
    fun p k pos lt => (glued p k lt.le).trans ((ite_eq_right pos.ne').trans (ite_eq_right lt.ne))⟩

/-- **Lemma 11.2.** Every double path that ends with enough non-reciprocal nodes compares a word with zero, whatever its
key words are. -/
theorem double_path_compares (admissible : Admissible S M) : ∃ route : Route a,
    ∀ (h : ℕ) (W : Wiring a h) (path : DoublePath W route) (key : Position a h → F),
      Nonempty (Comparison S M path key) := by
  obtain ⟨i, j, nonReciprocal⟩ := admissible.nonReciprocal
  obtain ⟨n, reaches⟩ := long_path_reaches_all admissible nonReciprocal
  refine ⟨⟨j, i, n⟩, fun h W path key => ?_⟩
  have long : n < path.length := path.long
  -- What the source sends along each path, and what the sink needs.
  obtain ⟨source, source_confined, entry, sends⟩ := exists_source admissible path.first (path.output · 0)
    (by simp [Fin.ext_iff, path.output_source]) fun p => key (path.column p 0, path.output p 0)
  obtain ⟨sink, sink_confined, exit, shows, needs⟩ := exists_sink admissible path.first (path.input · path.length)
    (by simp [Fin.ext_iff, path.input_sink]) (sign S ^ path.length)
  choose sent sent_class sends using sends
  choose needed needed_class needs using needs
  -- The nodes in between turn the one into the other.
  choose pairs first last passes using fun p => reaches path.length (path.input p) (path.output p) long
    (path.follows_route p) (sent p) (needed p) (sent_class p) (needed_class p)
  choose! inner inner_confined reads writes using fun p k pos lt =>
    exists_inner admissible (passes p k pos lt) (key (path.column p k, path.output p k))
  obtain ⟨inputs, at_source, at_sink, at_inner⟩ := path.exists_glued source sink inner
  refine ⟨inputs, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y j ⟨p, k, lt, ⟨-, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩⟩ B u
    rw [path.wire p k lt]
    trans pairs p (k + 1) B u
    · obtain early | final : k + 1 < path.length ∨ k + 1 = path.length := by omega
      · rw [at_inner p _ k.succ_pos early, reads p _ k.succ_pos early]
      · rw [final, at_sink, last, needs]
    · obtain rfl | pos := k.eq_zero_or_pos
      · rw [at_source, first, sends]
      · rw [at_inner p k pos lt, writes p k pos lt]
  · simpa only [DoublePath.entry, at_source] using entry
  · rintro p k le _ rfl
    obtain rfl | rfl | ⟨pos, lt⟩ : k = 0 ∨ k = path.length ∨ 0 < k ∧ k < path.length := by omega
    · have same (p') := (path.column_eq_iff p p' 0 0 le le).2 (by simp)
      rw [at_source]
      refine source_confined.mono ?_ ?_
      · rintro _ rfl
        exact .inr (Prod.ext (same 0) rfl)
      · rintro _ ⟨p', rfl⟩
        exact .inl ⟨p', 0, by omega, .inl ⟨same p', rfl⟩⟩
    · have same (p') := (path.column_eq_iff p p' _ _ le le).2 (by simp)
      rw [at_sink]
      refine sink_confined.mono ?_ ?_
      · rintro _ ⟨p', rfl⟩
        exact .inl ⟨p', path.length - 1, by omega, .inr (by rw [Nat.sub_add_cancel (by omega)]; exact ⟨same p', rfl⟩)⟩
      · rintro _ rfl
        exact .inr (Prod.ext (same 0) rfl)
    · rw [at_inner p k pos lt]
      refine (inner_confined p k pos lt).mono ?_ ?_
      · rintro _ rfl
        exact .inl ⟨p, k - 1, by omega, .inr (by rw [Nat.sub_add_cancel pos]; exact ⟨rfl, rfl⟩)⟩
      · rintro _ rfl
        exact .inl ⟨p, k, lt, .inl ⟨rfl, rfl⟩⟩
  · simpa only [DoublePath.exit, at_sink] using exit
  · simpa only [DoublePath.exit, at_sink] using shows

end RandomWiring
