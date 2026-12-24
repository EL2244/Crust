import KeysThatCompose.Background.Groups

/-!
# Matching two colorings of the letters

Both attacks in the reduction end in the same way. They color the letters once from the plaintexts and once from the
ciphertexts, so that the key carries the first coloring to the second, and they look for a permutation that does the
same. It is found by putting the letters right one at a time.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Finset

section
variable {n : ℕ} {K : Type} [DecidableEq K] (c c' : Fin n → K)

/-- If `π` sends `x` to a letter of the wrong color, let `x` trade places with a letter that is wrongly sent to the
color of `x`. -/
def putRight (π : Key n) (x : Fin n) : Key n :=
  if c' (π x) = c x then π
  else π * Equiv.swap x (((allOf (Fin n)).find? fun y => c' (π y) = c x ∧ c y ≠ c x).getD x)

/-- A permutation that carries the coloring `c` to the coloring `c'`, if there is one. -/
def matchColors : Key n := (allOf (Fin n)).foldl (fun π x => putRight c c' π x) 1

variable {c c'} {g : Key n}

/-- Each color occurs equally often on the two sides, so a misplaced letter has a letter to trade with. -/
theorem exists_trade (carries : ∀ x, c' (g x) = c x) {π : Key n} {x : Fin n} (wrong : c' (π x) ≠ c x) :
    ∃ y, c' (π y) = c x ∧ c y ≠ c x := by
  by_contra! none
  have fewer : #{y | c' (π y) = c x} < #{y | c y = c x} :=
    card_lt_card ⟨fun y hy => by simpa using none y (by simpa using hy),
      fun all => wrong (by simpa using all (show x ∈ ({y | c y = c x} : Finset _) by simp))⟩
  exact fewer.ne' (card_equiv (π⁻¹ * g) fun y => by simp [carries])

/-- One more letter is put right, and none is put wrong. -/
theorem color_putRight (carries : ∀ x, c' (g x) = c x) {π : Key n} {x z : Fin n} (hz : z = x ∨ c' (π z) = c z) :
    c' (putRight c c' π x z) = c z := by
  unfold putRight
  split_ifs with right
  · exact hz.elim (· ▸ right) id
  obtain ⟨y, found⟩ : ∃ y, ((allOf (Fin n)).find? fun y => c' (π y) = c x ∧ c y ≠ c x) = some y :=
    Option.isSome_iff_exists.1 (by simpa using exists_trade carries right)
  have trade : c' (π y) = c x ∧ c y ≠ c x := by simpa using List.find?_some found
  rw [found, Option.getD_some, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

theorem color_matchColors (carries : ∀ x, c' (g x) = c x) (z : Fin n) : c' (matchColors c c' z) = c z := by
  have sweep (l : List (Fin n)) (π : Key n) (hz : z ∈ l ∨ c' (π z) = c z) :
      c' (l.foldl (fun π x => putRight c c' π x) π z) = c z := by
    induction l generalizing π with
    | nil => simpa using hz
    | cons x l ih =>
      refine ih _ (or_iff_not_imp_left.2 fun notLater => color_putRight carries ?_)
      simpa [notLater] using hz
  exact sweep _ _ (.inl (mem_allOf z))

/-- If all letters have different colors, matching the colors finds the key. -/
theorem matchColors_eq (distinct : Function.Injective c) (carries : ∀ x, c' (g x) = c x) : matchColors c c' = g := by
  refine Equiv.ext fun x => ?_
  obtain ⟨y, hy⟩ := g.surjective (matchColors c c' x)
  rw [← hy, distinct (show c y = c x by rw [← carries, hy, color_matchColors carries])]

end

@[ptime] theorem ptime_matchColors {α : Type} {e : α → Tree} {n : α → ℕ} {K : α → Type} [∀ a, Coded (K a)]
    [∀ a, DecidableEq (K a)] {c c' : ∀ a, Fin (n a) → K a} (hn : PTime e n) (hc : PTime e c) (hc' : PTime e c') :
    PTime e fun a => matchColors (c a) (c' a) := by
  unfold matchColors putRight
  ptime

end KeysThatCompose
