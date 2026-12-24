import SecretSBoxes.Cipher.Coins
import SecretSBoxes.Cipher.Secret

/-!
# Publishing a coin through an example (Section 4.1)

A question and a candidate answer describe a change of two words. Publish a random point before the change, and let the coin
choose whether to publish the value before the change or after it. If the change cancels, the value does not depend on the
coin. For any other change, a holder of the secret can evaluate the function at the point and so read the coin.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Cryptography Fintype
variable {n w m : ℕ}

/-- One value for each coin. -/
abbrev PerCoin (n w m : ℕ) (X : Type) : Type := Slot (Question n w) w m → X

/-- The point `p` with the two words of the question, and the value that it has with the words `e` in their place. -/
def FullKey.probe (κ : FullKey n w) (q : Question n w) (e : Word w × Word w) (p : Point (Others n) w) :
    Point (Others n) w × Word w :=
  (write Sum.isRight q.2.1 q.2.2 p, (κ.link q.1).eval (write Sum.isRight q.2.1 e p))

/-- The coin chooses the two words before the change or after it. -/
def chosen (coins : PerCoin n w m F2) : PerCoin n w m (Word w × Word w) :=
  fun h => if coins h = 1 then (h.candidate, 0) else h.question.2.2

/-- What is published for the coins. -/
def FullKey.probes (κ : FullKey n w) (coins : PerCoin n w m F2) (points : PerCoin n w m (Point (Others n) w)) :
    PerCoin n w m (Point (Others n) w × Word w) :=
  fun h => κ.probe h.question (chosen coins h) (points h)

/-- The coins of the changes that cancel leave no trace. -/
theorem FullKey.probes_readable (κ : FullKey n w) (coins : PerCoin n w m F2) (points) :
    κ.probes (readable κ.secret coins) points = κ.probes coins points := funext fun h => by
  by_cases cancels : h.candidate = κ.secret h.question
  · have same := ((κ.link h.question.1).eval_write_eq_iff _ _ _ (points h)).2 cancels
    simp only [probes, probe, chosen, readable, ite_eq_left cancels, zero_ne_one, ite_false]
    split_ifs
    exacts [congrArg _ same.symm, rfl]
  · simp only [probes, chosen, readable, ite_eq_right cancels]

/-- The public parameter has a few samples, and what is published for the coins. -/
abbrev Parameter (n w m : ℕ) : Type := Data (n + 2) w (N w ^ 3) × PerCoin n w m (Point (Others n) w × Word w)

/-- A holder of the secret tests whether each published value is the value at its point. -/
def readCoins (z : Parameter n w m × (Question n w × Fin w → F2)) : PerCoin n w m F2 :=
  fun h => truth (evaluate h.question.1 (fun q t => z.2 (q, t), z.1.1) (z.1.2 h).1 = (z.1.2 h).2) + 1

theorem FullKey.Sufficient.readCoins_eq {κ : FullKey n w} {data} (sufficient : κ.Sufficient data) (coins : PerCoin n w m F2)
    (points) : readCoins ((data, κ.probes coins points), bitsOf κ.secret) = readable κ.secret coins := funext fun h => by
  have changes : _ ↔ h.candidate = κ.secret h.question :=
    eq_comm.trans ((κ.link h.question.1).eval_write_eq_iff h.question.2.1 h.question.2.2 h.candidate (points h))
  refine (congrArg (fun v => truth (v = (κ.probes coins points h).2) + 1) (sufficient _ _)).trans ?_
  rcases F2.eq_zero_or_one (coins h) with coin | coin
  · simp [probes, probe, chosen, readable, truth, coin]
  · simp only [probes, probe, chosen, readable, coin, ite_true, changes, truth]
    split_ifs <;> rfl

/-- The labels: the strings of the right guesses, from the coins that the secret reveals. -/
def labels (z : Parameter n w m × (Question n w × Fin w → F2)) (q : Question n w × Fin w) : Str m :=
  strings (readCoins z) q (z.2 q)

theorem FullKey.Sufficient.labels_eq {κ : FullKey n w} {data} (sufficient : κ.Sufficient data) (coins : PerCoin n w m F2)
    (points) : labels ((data, κ.probes coins points), bitsOf κ.secret) = fun q => strings coins q (bitsOf κ.secret q) :=
  funext fun q => by rw [labels, sufficient.readCoins_eq, strings_readable]

/-! ## The cost of the labels -/

theorem card_hidden_bits_le (large : 2 * n + 2 ≤ w) : card (Question n w × Fin w) ≤ w * w * (w * (N w * N w)) * w := by
  simp only [card_prod, card_sum, ↓card_word, card_fin]
  gcongr <;> omega

theorem labels_circuit : ∃ s : ℕ → ℕ,
    (∀ n w m, 2 * n + 2 ≤ w → HasCirc (labels (n := n) (w := w) (m := m)) (m * s w)) ∧ PolyInN s := by
  obtain ⟨s, evaluates, _⟩ := evaluate_circuit
  obtain ⟨b, bit, _⟩ : ∃ b : ℕ → ℕ, (∀ n w m, 2 * n + 2 ≤ w → ∀ q i,
      HasCirc (fun z : Parameter n w m × _ => labels z q i) (b w)) ∧ PolyInN b := by
    have coin n w m (large : 2 * n + 2 ≤ w) (h : Slot (Question n w) w m) :
        HasCirc (fun z => readCoins z h) (s w + 0 + 2 * len (Word w) + 0 + len F2) := by
      have input := IsProj.id (α := Parameter n w m × (Question n w × Fin w → F2))
      have published := (IsProj.apply h).comp input.fst.snd
      have secret := IsProj.pi fun q : Question n w => .pi fun t : Fin w => (IsProj.apply (q, t)).comp input.snd
      have value := (evaluates n w h.question.1 large).comp_proj ((secret.prodMk input.fst.fst).prodMk published.fst)
      exact ((Decides.eq value (wires _ published.snd)).hasCirc.add (wires _ (.const (1 : F2)))).congr fun _ => rfl
    have bit n w m large (q : Question n w × Fin w) (i : Fin m) :=
      HasCirc.cases (wires _ ((IsProj.apply q).comp (IsProj.id (α := Parameter n w m × (_ → F2))).snd)) fun guess =>
        (HasCirc.sum {v : Word w | v q.2 ≠ guess} fun v _ => coin n w m large (q, guess, i, v)).mono
          (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
    exact ⟨_, bit, by poly_in_N⟩
  refine ⟨fun w => w * w * (w * (N w * N w)) * w * b w, fun n w m large => ?_, by poly_in_N⟩
  refine (HasCirc.pi_const fun q => HasCirc.pi_const (bit n w m large q)).mono ?_
  rw [card_fin, mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_hidden_bits_le large))

end SecretSBoxes.Cipher
