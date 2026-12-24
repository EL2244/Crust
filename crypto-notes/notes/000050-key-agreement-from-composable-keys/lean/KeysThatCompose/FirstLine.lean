import KeysThatCompose.Counting
import KeysThatCompose.Derivations.Sampling
import KeysThatCompose.Reduction

/-!
# To read the first line is to see the marks (Lemma 8.2)

The first line of the counting derivation says that `n - 3` of the marks are hidden. A holding of it consists of masked
copies of Bob's tuple with and without marks. If `n - 3` of the marks are left out, then their literals become true, so
does the line, and its value is hidden perfectly.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Derivations Counting

section
variable {n : ℕ} {X : Type} [MulAction (Key n) X] (w : Tuple n X) (y : Coordinate n → Tuple n X)

/-- The sides of the literals in the first line, with `y i` in place of the tuple that is marked at `i`. -/
def shownSides : Holding (Share n) (Triple (Tuple n X)) := fun v j =>
  (coordinate v).elim (((derivation w).line 0).sides (thrice w) v j) fun i => thrice (if j = 0 then w else y i)

/-- Alice's opening, made from those sides. -/
def opening (a : F2) : Law (Holding (Share n) (Triple (Tuple n X))) :=
  shuffled ((derivation w).line 0).scheme ((derivation w).line 0).masks a (shownSides w y)

/-- With every mark in place, this is her opening in the protocol. -/
theorem opening_marked : opening w (markedOutside w ∅) = ((derivation w).line 0).holding (thrice w) := by
  suffices same : shownSides w (markedOutside w ∅) = ((derivation w).line 0).sides (thrice w) from
    funext fun a => congrArg (shuffled _ _ a) same
  funext v j
  rcases h : coordinate v with _ | i
  · rw [shownSides, h, Option.elim_none]
  · rw [shownSides, h, Option.elim_some, Line.sides, label_first w h]
    exact congrArg thrice (by by_cases h : j = 0 <;> simp [Literal.of, markedOutside, h] :
      (if j = 0 then w else markedOutside w ∅ i) = (Literal.of (hiders i) 1 (mark i)).side j • w)

/-- Alice masks `y i` afresh, so an earlier mask on it makes no difference. -/
theorem opening_masked {i : Coordinate n} {g : Tuple n (Key n)} (hg : g ∈ hiders i) (a : F2) :
    opening w (Function.update y i (g • y i)) a = opening w y a := by
  have isMask := (valid_derivation w).masks 0 (Nat.zero_le _)
  refine shuffled_congr isMask fun v j => ?_
  by_cases shown : coordinate v = some i ∧ j ≠ 0
  · simp only [shownSides, Line.masks, shown.1, shown.2, label_first w shown.1, Option.elim_some, ite_false,
      Function.update_self]
    exact Masked.lift ⟨g, mem_support_uniformIn.2 hg, rfl⟩
  · rw [show shownSides w (Function.update y i (g • y i)) v j = shownSides w y v j by
      unfold shownSides
      rcases h : coordinate v with _ | k
      · rfl
      · by_cases k = i <;> simp_all]
    exact (isMask v).masked_self _

theorem commitsUnderMarks_opening (large : 4 ≤ n) : CommitsUnderMarks (opening (n := n) (X := X)) where
  mark w y _ _ before := opening_masked w y (mark_mem_hiders before)
  key w y i _ fixes := opening_masked w y (key_mem_hiders i fixes)
  hides w S changes many := by
    obtain ⟨c, sharing, support⟩ := first_true w large changes many
    have isMask := (valid_derivation w).masks 0 (Nat.zero_le _)
    refine shuffled_eq_of_hiding isMask sharing (fun v one => ?_) 1
    obtain ⟨i, leftOut, h⟩ := support v (one ▸ one_ne_zero)
    simpa [shownSides, h, markedOutside, leftOut] using (isMask v).masked_self (thrice w)

end

set_option synthInstance.maxSize 1024 in
@[ptime] theorem papprox_opening {α : Type} {e : α → Tree} {n : α → ℕ} {X : α → Type} [∀ a, Coded (X a)]
    [∀ a, MulAction (Key (n a)) (X a)] {w : ∀ a, Tuple (n a) (X a)} {y : ∀ a, Coordinate (n a) → Tuple (n a) (X a)}
    {s : α → F2} (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hw : PTime e w) (hy : PTime e y)
    (hs : PTime e s) : PApprox e fun a => opening (w a) (y a) (s a) := by
  have line : PLine e fun a => (derivation (w a)).line 0 :=
    (pderivation hX hn hw).line.pull (fun a => ⟨a, 0⟩) (PTime.ptree_ext (ι := fun _ => ℕ) (.const 0))
  have shares := listed_share hn
  have sides : PTime e fun a => ((derivation (w a)).line 0).sides (thrice (w a)) := by ptime
  have shown : PTime e fun a => shownSides (w a) (y a) := by
    unfold shownSides
    ptime
  exact (line.papprox_shuffles shares hs).map (f := fun a k => shuffle k (shownSides (w a) (y a))) (by ptime)

end KeysThatCompose
