import SymmetricActions.Protocol.Parties

/-! # Error and secrecy of the protocol (Theorem 8.14 (b) and (c), and Remark 8.15)

Here Eve is any randomized function. The distinguishers simulate a session around a challenge card and see whether she finds
its key. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity
set_option synthInstance.maxSize 2000

variable {n m N d r : ℕ} {I J X : Type} [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I] [Coded I]
  [Fintype J] [DecidableEq J] [Coded J]

/-- What is built into a distinguisher: the runs with a flipped bit, the run that gets the challenge, the guess that is announced
for it, the sides of its first deck, the place of the challenge in that deck, and Alice's secret. -/
abbrev Hint (n : ℕ) (I T : Type) : Type := Finset T × T × F2 × (Leaf n I × F2 → F2) × (Leaf n I × F2) × F2

/-- The steps of the two hybrid arguments, for the sharing `c` of the premise of the program `j`. -/
def hintOf (j : J) (c : Leaf n I → F2) (k : (Leaf n I × F2) × Fin (N + 1) × F2 × F2) : Hint n I (J × Fin (N + 1)) :=
  ({j} ×ˢ earlier k.2.1, (j, k.2.1), k.2.2.1, mixedSides c (earlier k.1), k.1, k.2.2.2)

theorem mass_add_one (μ : Law F2) (b : F2) : μ.mass (b + 1) = 1 - μ.mass b := by
  rw [Law.mass, Law.mass, ← Law.pr_not]
  exact Law.pr_congr _ fun a => (by decide : ∀ a b : F2, a = b + 1 ↔ ¬a = b) a b

variable (P : J → Program n I m)

/-- The messages and Bob's key of a session that is simulated around a challenge. -/
def simulate (hint : Hint n I (J × Fin (N + 1))) (x : X) (challenge : Card n X)
    (coins : GadgetCoins n I m × (J → F2) × (J × Fin (N + 1) → RunCoins n I m)) : View n I m (J × Fin (N + 1)) X × F2 :=
  (publish P x (planted (runOf P x) guessOf hint.1 hint.2.1 hint.2.2.1
    ((P hint.2.1.1).challenged x hint.2.2.2.1 hint.2.2.2.2.1 hint.2.2.2.2.2 challenge coins.1) coins.2.1 coins.2.2),
    sumOfKeys (active P x) coins.2.1)

/-- The probability that Eve finds the key of that session. -/
def score (eve : X × View n I m (J × Fin (N + 1)) X → Law F2) (hint : Hint n I (J × Fin (N + 1))) (x : X)
    (challenge : Card n X) : ℝ :=
  (law (simulate P hint x challenge)).ex fun v => (eve (x, v.1)).mass v.2

variable {P} (runnable : Runnable P d) {ε : ℝ}
  {draw : Cryptography.Str r → AliceCoins n I m (J × Fin (N + 1)) × (J → F2) × BobCoins n I m (J × Fin (N + 1))}
  (fair : Close ε (law draw) (unif _))
include fair

omit [DecidableEq I] [Coded I] [DecidableEq J] [Coded J] in
theorem close_coins : Close (ε + ε) (drawn draw) ((unif _).prod (unif _)) := by
  unfold drawn
  convert (fair.prod fair).map fun p => byRuns (p.1.1, p.2.2) using 1
  rw [unif_prod_unif, ← law_bijective byRuns.bijective]
  refine Law.ext' fun φ => ?_
  rw [ex_law, Law.ex_map, Law.ex_prod, ex_unif_pair, eq_comm, ex_unif_pair]
  refine Law.ex_congr _ fun a => ?_
  dsimp only
  rw [Law.ex_const, ex_unif_pair]
  dsimp only
  rw [Law.ex_const]

include runnable

theorem Runnable.error_le (x : X) : ((((parties P N).blackBox d draw).acting X).on x).error ≤
    Fintype.card J * Real.exp (-(2 * (N + 1 : ℕ) * (1 / (2 * (4 * m + 1))) ^ 2)) + (ε + ε) := by
  let wrong (p : (J → F2) × (J × Fin (N + 1) → RunCoins n I m)) : Prop :=
    ∃ j, (majority fun i => p.1 j + guessOf (p.2 (j, i)) + (p.2 (j, i)).1) ≠ p.1 j
  rw [runnable.error_eq]
  refine le_trans ?_ (((close_coins fair).pr_le wrong).trans (add_le_add ?_ le_rfl))
  · exact Law.pr_mono _ fun p ne => by_contra fun right => ne (congrArg _ (funext fun j => not_not.1 fun h => right ⟨j, h⟩))
  · rw [Law.pr_prod]
    refine Law.ex_le_const _ fun keys => pr_majority_ne (N := N + 1) (ε := 1 / (2 * (4 * m + 1))) keys
      (secret := Prod.fst) (guess := guessOf (n := n) (I := I) (m := m)) (by positivity) ?_
    rw [pr_unif_prod]
    exact Law.const_le_ex _ fun a => ((pr_unif_fst (guess · a = a)).trans (pr_guess_eq a)).ge

/-- If no distinguisher tells apart the sides of its claim, then Eve has little advantage. -/
theorem Runnable.advantage_le {x : X} {j : J} (hj : active P x j) {c : Leaf n I → F2} (hc : (P j).premise.IsSharing 1 c)
    (eve : X × View n I m (J × Fin (N + 1)) X → Law F2) {γ : ℝ}
    (blind : ∀ k,
      let accepts (b : F2) := (unif (Perm (Fin n))).ex fun g =>
        score P eve (hintOf j c k) x (shuffle g (face x ((P j).premise.claim k.1.1) b))
      |accepts (c k.1.1 + k.1.2) - accepts k.1.2| ≤ γ) :
    (((parties P N).blackBox d draw).acting X).advantage x eve ≤ (N + 1 : ℕ) * (Fintype.card (Leaf n I × F2) * γ) + (ε + ε) := by
  have ideal := Cards.advantage_le (N := N + 1) (runOf P x) guessOf hj (eve := fun w b => (eve (x, publish P x w)).mass b)
    (δ := Fintype.card (Leaf n I × F2) * γ) (fun w b => mass_add_one _ b) fun i σ => by
      have bound := (runnable.valid j).correlation_le (γ := γ) x hc fun τ => (unif (J → F2)).ex fun keys =>
        (unif (J × Fin (N + 1) → RunCoins n I m)).ex fun ω =>
          (eve (x, publish P x (planted (runOf P x) guessOf ({j} ×ˢ earlier i) (j, i) σ τ keys ω))).mass
            (sumOfKeys (active P x) keys)
      simp only [guessOf, runOf] at bound ⊢
      refine bound fun k a => ?_
      simpa only [score, simulate, hintOf, ex_law, ex_unif_pair (Ξ := GadgetCoins n I m), ex_unif_pair (Ξ := J → F2)] using
        blind (k, i, σ, a)
  have close := (abs_le.1 ((close_coins fair).abs_ex_sub_le (φ := fun p => (eve (x, viewOf P x p)).mass (bobKey P x p))
    (fun _ => Law.mass_nonneg ..) fun _ => Law.mass_le_one ..)).2
  refine (runnable.advantage_eq draw x eve).trans_le ?_
  simp only [Law.ex_prod, viewOf, bobKey] at close ⊢
  linarith

end SymmetricActions.Cards
