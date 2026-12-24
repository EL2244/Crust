import NashFromLpn.Boxes.Welding
import Shared.Probability.Part

/-!
# Why there is no shortcut (Sections 2.3 and 9.1)

We publish one encoding for each level of the tree. The proof welds a random leaf shut, and then the boxes above it, one
after another. Nobody notices, and in the end no guess opens the root. The walk has to visit every box, but here there are only
`3 N + 1` changes, so the loss is polynomial.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding Spare

section
variable {N : ℕ} (G : Generator N) (E : BoxEncoding N)

/-! ## What is published -/

/-- A uniform key for each of the levels `0, …, 3 N`. -/
def levelKeys (N : ℕ) : Law (ℕ → Str N) :=
  law fun (k : Fin (3 * N + 1) → Str N) i => if h : i < 3 * N + 1 then k ⟨i, h⟩ else 0

/-- An encoded program for each level. -/
abbrev Programs : Type := Fin (3 * N + 1) → Str E.length

/-- Each level `i` is published in the state `a i`, with coins of its own. -/
def publishAll (a : ℕ → BoxState N) : Law (Programs E) := law fun (c : Fin (3 * N + 1) → Coins E) i => publish E (a i) (c i)

/-- The paper's tuple `E`, as in (8.2). -/
def published : Law (Programs E) := (levelKeys N).bind fun k => publishAll E fun i => level G i (k i) (k (i + 1))

/-- To try a guess on a box, run the program of its level. -/
def boxesOf (V : Programs E) : Boxes (3 * N) :=
  fun p w => if h : p.length < 3 * N + 1 then E.read (V ⟨p.length, h⟩) (attempt p w) else 0

/-! ## The hybrids -/

/-- Level `i` of the tree in which the branch `z` is welded shut from level `t` down. -/
def weldedFrom (t : ℕ) (z : List F2) (k : ℕ → Str N) (i : ℕ) : BoxState N :=
  if i < t then level G i (k i) (k (i + 1)) else weld G (z.take i) (k i) (k (i + 1))

/-- The paper's `Vₜ`. -/
def hybrid (t : ℕ) : Law (Programs E) :=
  (levelKeys N).bind fun k => (unif (Str (3 * N))).bind fun z => publishAll E (weldedFrom G t (List.ofFn z) k)

theorem hybrid_top : hybrid G E (3 * N + 1) = published G E := by
  simp only [hybrid, published, publishAll, weldedFrom, Fin.is_lt, ite_true, Law.bind_const]

/-- A reduction is given the text for level `i`, and publishes the other levels itself. -/
def around (i : ℕ) (a : ℕ → BoxState N) (text : Str E.length) (c : Fin (3 * N + 1) → Coins E) : Programs E :=
  fun j => if j.val = i then text else publish E (a j) (c j)

theorem publishAll_eq {i : ℕ} (hi : i < 3 * N + 1) {a : ℕ → BoxState N} (a' : ℕ → BoxState N)
    (same : ∀ j < 3 * N + 1, j ≠ i → a j = a' j) :
    publishAll E a = (law (publish E (a i))).bind fun text => law (around E i a' text) := by
  rw [publishAll, ← law_comp (law_update ⟨i, hi⟩), law_prod']
  refine congrArg (unif _).bind (funext fun c => law_congr fun c' => funext fun j => ?_)
  by_cases here : j.val = i
  · simp [around, ← here]
  · simp [around, here, Fin.ext_iff, same j j.2 here]

theorem levelKeys_resample {α : Type} {i : ℕ} (hi : i < 3 * N + 1) (f : (ℕ → Str N) → Law α) :
    (levelKeys N).bind f = (levelKeys N).bind fun k => (unif _).bind fun k' => f (Function.update k i k') := by
  conv_lhs => rw [levelKeys, ← law_comp (law_update ⟨i, hi⟩), law_prod]
  refine congrArg (unif _).bind (funext fun k => congrArg (unif _).bind (funext fun k' => congrArg f (funext fun j => ?_)))
  by_cases here : j = i <;> simp [here, hi]

/-- The key of level `i` may be drawn last. -/
theorem hybrid_resample {i : ℕ} (hi : i < 3 * N + 1) (t : ℕ) :
    hybrid G E t = (levelKeys N).bind fun k => (unif (Str (3 * N))).bind fun z => (unif _).bind fun k' =>
      publishAll E (weldedFrom G t (List.ofFn z) (Function.update k i k')) :=
  (levelKeys_resample hi _).trans (congrArg _ (funext fun _ => Law.bind_comm ..))

end

/-- The first change welds a leaf. -/
theorem hybrid_leaf : ∃ e, ∀ {N : ℕ} {G : Generator N} {E : BoxEncoding N} {A : Budget}, Secure G (boxProgram G) E A →
    hybrid G E (3 * N + 1) ∼[A, e] hybrid G E (3 * N) := by
  apply Exists.intro
  intro N G E A h
  have isolate (t : ℕ) (low : 3 * N ≤ t) (k z) := publishAll_eq E (Nat.lt_succ_self _) (a := weldedFrom G t z k)
    (fun i => level G i (k i) (k (i + 1))) fun j _ _ => ite_eq_left (by omega)
  exact .fix fun k => ((weld_leaf.choose_spec h (k (3 * N)) (k (3 * N + 1))).bind
    (.of_small (unif _) (F := around E (3 * N) fun i => level G i (k i) (k (i + 1)))
      (by unfold around; small [h.generator]))).congr
      (by simp only [isolate _ (Nat.le_succ _)]; simp [weldedFrom, unif_map])
      (by simp only [isolate _ le_rfl]; simp [weldedFrom, unif_map, List.take_of_length_le])

/-- Each later change welds the next box up. We fix the branch, and all the keys but that of the level below. The other levels
depend on this key only through its punctured form. -/
theorem weld_level : ∃ e, ∀ {N : ℕ} {G : Generator N} {E : BoxEncoding N} {A : Budget}, Secure G (boxProgram G) E A →
    ∀ i < 3 * N, ∀ (k : ℕ → Str N) (z : List F2), z.length = 3 * N →
      ((unif _).bind fun k' => publishAll E (weldedFrom G (i + 1) z (Function.update k (i + 1) k'))) ∼[A, e]
        (unif _).bind fun k' => publishAll E (weldedFrom G i z (Function.update k (i + 1) k')) := by
  apply Exists.intro
  intro N G E A h i inner k z branch
  have length (j : ℕ) (le : j ≤ 3 * N) : (z.take j).length = j := List.length_take_of_le (branch ▸ le)
  let others (K : Fin (2 * (3 * N)) → Str N) (j : ℕ) : BoxState N :=
    if j = i + 1 then Weldable.welded (z.take j) (Lock.siblings G j K (puncture G _ (k (j + 1)) (z.take j)))
    else weldedFrom G i z k j
  have isolate (t : ℕ) (near : t = i ∨ t = i + 1) (k' : Str N) := publishAll_eq E (Nat.lt_succ_of_lt inner)
    (a := weldedFrom G t z (Function.update k (i + 1) k')) (others (puncture G _ k' (z.take (i + 1)))) fun j _ other => by
      by_cases below : j = i + 1
      · have siblings := Lock.coPath_from_punctured_keys G ((length (i + 1) inner).trans_le inner) k' (k (i + 1 + 1)) []
        simp only [length (i + 1) inner, List.append_nil] at siblings
        simp only [others, weldedFrom, below, ite_eq_right (show ¬i + 1 < t by omega), ite_true, weld, otherBoxes, length (i + 1) inner,
          Function.update_self, Function.update_of_ne (show i + 1 + 1 ≠ i + 1 by omega), siblings]
      · simp [others, weldedFrom, show j < t ↔ j < i by omega, below, other]
  have welded := weld_box.choose_spec h (z.take i) z[i] (k i) ((length i inner.le).trans_lt inner)
  rw [← List.take_succ_eq_append_getElem, length i inner.le] at welded
  exact (welded.bind (.of_small (unif _) (F := fun Kt => around E i (others Kt.1) Kt.2) (by
    unfold around others publish Weldable.welded
    small [h.generator, h.size.encoding, small_siblings]))).congr
      (by simp only [isolate _ (.inr rfl)]; simp [weldedFrom, unif_map])
      (by simp only [isolate _ (.inl rfl)]; simp [weldedFrom, unif_map])

/-- **The hybrid argument.** The published boxes look like boxes with one whole branch welded shut. -/
theorem published_alike_welded : ∃ e, ∀ {N : ℕ} {G : Generator N} {E : BoxEncoding N} {A : Budget},
    Secure G (boxProgram G) E A → published G E ∼[A, e] hybrid G E 0 := by
  obtain ⟨e₁, inner⟩ := weld_level
  obtain ⟨e₂, leaf⟩ := hybrid_leaf
  refine ⟨1 + (e₁ + e₂), fun {N G E A} h => ?_⟩
  rw [← hybrid_top]
  refine .symm (.hybrid (hybrid G E) (.of_le_base (le_trans (by simp; omega) h.box)) fun i _ =>
    .symm (.by_cases (i < 3 * N) (fun lt => ?_) fun _ => ?_))
  · rw [hybrid_resample G E (Nat.succ_lt_succ lt), hybrid_resample G E (Nat.succ_lt_succ lt)]
    exact .fix fun k => .fix fun z => inner h i lt k _ List.length_ofFn
  · obtain rfl : i = 3 * N := by omega
    exact leaf h

end NashFromLpn
