import RandomWiring.Network.Locality

/-!
# Advice

An attacker of size `2 ^ n ^ s` can try all values of a few words that depend on the round keys. So it may use anything
that these words determine.
-/

namespace RandomWiring

variable {K X Y : Type} {Z Z' : ℕ} {g : K → X}

/-- Among `Z` guesses for `κ`, there is always one that gives the right value of `g`. -/
def Guessable (Z : ℕ) (g : K → X) : Prop := ∃ guesses : Finset K, guesses.card ≤ Z ∧ ∀ κ, ∃ κ' ∈ guesses, g κ' = g κ

theorem Guessable.mono (guessable : Guessable Z g) (le : Z ≤ Z') : Guessable Z' g :=
  let ⟨guesses, few, right⟩ := guessable
  ⟨guesses, few.trans le, right⟩

theorem Guessable.comp (guessable : Guessable Z g) (f : X → Y) : Guessable Z fun κ => f (g κ) :=
  let ⟨guesses, few, right⟩ := guessable
  ⟨guesses, few, fun κ => let ⟨κ', mem, same⟩ := right κ; ⟨κ', mem, congrArg f same⟩⟩

theorem Guessable.of_advice {A : Type} [Fintype A] [Nonempty K] (advice : K → A)
    (determined : g.FactorsThrough advice) : Guessable (Fintype.card A) g := by
  classical
  exact ⟨Finset.univ.image (Function.invFun advice), Finset.card_image_le, fun κ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (advice κ)), determined (Function.invFun_eq ⟨κ, rfl⟩)⟩⟩

/-- The advice consists of the key words of some wires and of some further words, with `B` bits in all. -/
theorem Guessable.of_words {F ι : Type} [Words F] [Fintype ι] {a h B : ℕ} {g : RoundKeys F a h → X}
    (wires : Finset (ℕ × Position a h)) (words : RoundKeys F a h → ι → F)
    (determines : ∀ κ κ', AgreeOn wires κ κ' → words κ = words κ' → g κ = g κ')
    (short : width F * (wires.card + Fintype.card ι) ≤ B) : Guessable (2 ^ B) g := by
  classical
  refine (Guessable.of_advice (fun κ : RoundKeys F a h => (fun w : wires => κ w.1.1 w.1.2, words κ)) fun κ κ' same =>
    determines κ κ' (fun w mem => congrFun (congrArg Prod.fst same) ⟨w, mem⟩) (congrArg Prod.snd same)).mono ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ← pow_add, card_word, ← pow_mul, Fintype.card_coe]
  exact Nat.pow_le_pow_right two_pos short

end RandomWiring
