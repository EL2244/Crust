import OneInstance.Gates.Elimination

/-!
# The gates of a trial

Each layer of a trial runs the next layer once. Shuffling and guessing make one pass over the entries of the system, and
mixing makes one pass for each spare row. This is far less than the elimination, which makes a pass for each of `n` columns.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Cryptography.Noise Matrix
open Fintype (card)

variable {rows spare columns n l : Type} [Fintype rows] [Fintype spare] [Fintype columns]
  [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]

/-- A disguise makes a random choice, changes the input accordingly, and runs the test. -/
private theorem disguise {X Q Ω : Type} [Bits X] [Bits Q] {s : ℕ} (μ : Law Ω) {change : Ω → X → Q}
    (circuit : ∀ ω, HasCirc (change ω) s) : BlackBox (fun (T : Q → Law Bool) x => μ.bind fun ω => T (change ω x)) 1 s :=
  .draw μ fun ω => (BlackBox.self.comp (circuit ω)).mono le_rfl (zero_add s).le

private theorem entry (i : rows) (k : columns) : IsProj fun x : System Zq rows columns => x.1 i k :=
  isProj_entry IsProj.id.fst i k

private theorem rightSide (i : rows) : IsProj fun x : System Zq rows columns => x.2 i := (IsProj.apply i).comp IsProj.id.snd

theorem blackBox_shuffled :
    BlackBox (shuffled : SystemTest Zq rows columns → _) 1 (card rows * (card columns + 1) * 1859) := by
  refine disguise (unif (Shuffle columns))
    (change := fun σ (x : System Zq rows columns) => (of fun i => shuffle σ (x.1 i), x.2)) fun σ =>
    hasCirc_system (fun i k => ?_) fun i => (rightSide i).hasCirc
  by_cases negated : σ.2 k <;> simp only [of_apply, shuffle, negated, Bool.false_eq_true, ↓reduceIte]
  · exact hasCirc_neg (entry _ _)
  · exact (entry _ _).hasCirc

theorem blackBox_guessed [DecidableEq columns] (j : columns) (g : Zq) :
    BlackBox (guessed j g : SystemTest Zq rows columns → _) 1 (card rows * (card columns + 1) * 1859) := by
  refine disguise (unif (rows → Zq))
    (change := fun v (x : System Zq rows columns) => (x.1.updateCol j (x.1.col j + v), x.2 + g • v))
    fun v => hasCirc_system (fun i k => ?_) fun i => hasCirc_add_mul (rightSide i) (.const g) (.const (v i))
  exact (hasCirc_add_mul (entry i k) (.const (if k = j then 1 else 0)) (.const (v i))).congr fun x => by
    by_cases h : k = j <;> simp [h]

theorem blackBox_mixed : BlackBox (mixed : SystemTest Zq rows columns → SystemTest Zq (rows ⊕ spare) columns) 1
    (card rows * (card columns + 1) * (card spare * 1859)) := by
  have combine (b : spare → Zq) {c : System Zq (rows ⊕ spare) columns → Zq}
      {w : spare → System Zq (rows ⊕ spare) columns → Zq} (hc : IsProj c) (hw : ∀ r, IsProj (w r)) :
      HasCirc (fun x => c x + ∑ r, b r * w r x) (card spare * 1859) :=
    hasCirc_add_sum Finset.univ hc fun r => hasCirc_add_mul IsProj.id.snd (.const (b r)) ((hw r).comp IsProj.id.fst)
  refine disguise (unif (Matrix rows spare Zq)) (change := fun B (x : System Zq (rows ⊕ spare) columns) =>
      (x.1.toRows₁ + B * x.1.toRows₂, x.2 ∘ .inl + B *ᵥ (x.2 ∘ .inr))) fun B =>
    hasCirc_system (fun i k => ?_) fun i => ?_
  · exact (combine (B i) (entry (Sum.inl i) k) fun r => entry (Sum.inr r) k).congr fun _ => rfl
  · exact (combine (B i) (rightSide (Sum.inl i)) fun r => rightSide (Sum.inr r)).congr fun _ => rfl

/-- The gates of a trial on a system with `2n` columns, for a test that reads the given number of rows. -/
def trialGates (n rows spare : ℕ) : ℕ := eliminationGates n rows + (spare + 2) * (rows * (n + n + 1) * 1859)

/-- A trial for a padding runs the test once. -/
theorem blackBox_paddingTrial : BlackBox (fun D : SystemTest Zq (n ⊕ l) n => mixed (spare := spare) (run D)) 1
    (trialGates (card n) (card n + card l) (card spare)) :=
  (blackBox_mixed.nest (blackBox_shuffled.nest blackBox_eliminated)).mono le_rfl <| by
    simp only [trialGates, Fintype.card_sum]
    generalize (card n + card l) * (card n + card n + 1) = entries
    linarith [entries.zero_le]

/-- So does a trial for a guess. -/
theorem blackBox_guessTrial (j : n ⊕ n) (g : Zq) :
    BlackBox (fun D : SystemTest Zq (n ⊕ l) n => mixed (spare := spare) (guessed j g (run D))) 1
      (trialGates (card n) (card n + card l) (card spare)) :=
  (blackBox_mixed.nest ((blackBox_guessed j g).nest (blackBox_shuffled.nest blackBox_eliminated))).mono le_rfl <|
    le_of_eq (by simp only [trialGates, Fintype.card_sum]; ring)

end OneInstance
