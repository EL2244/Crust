import OneWayHelp.Protocol.Amplification

/-! # Protocols with three messages, and running them in parallel -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-- A protocol on its natural types. Alice has a uniform secret in `A`, and Bob has one in `B`. -/
structure ThreeMessages (A B M₁ M₂ M₃ K : Type) where
  /-- Bob's first message. -/
  first : B → M₁
  /-- Alice's message. -/
  second : A × M₁ → M₂
  /-- Bob's last message, and his key. -/
  third : B × M₂ → M₃ × K
  /-- Alice's key. -/
  finish : A × M₁ × M₃ → K

namespace ThreeMessages

section
variable {A B M₁ M₂ M₃ K : Type} (P : ThreeMessages A B M₁ M₂ M₃ K)

/-- The transcript and Bob's key, for given secrets. -/
def run (s : A × B) : (M₁ × M₂ × M₃) × K :=
  let m₁ := P.first s.2
  let m₂ := P.second (s.1, m₁)
  let last := P.third (s.2, m₂)
  ((m₁, m₂, last.1), last.2)

/-- Alice's key, for given secrets. -/
def keyA (s : A × B) : K := P.finish (s.1, (P.run s).1.1, (P.run s).1.2.2)

/-- `r` independent copies, side by side. -/
def parallel (r : ℕ) : ThreeMessages (Fin r → A) (Fin r → B) (Fin r → M₁) (Fin r → M₂) (Fin r → M₃) (Fin r → K) where
  first b i := P.first (b i)
  second q i := P.second (q.1 i, q.2 i)
  third q := (fun i => (P.third (q.1 i, q.2 i)).1, fun i => (P.third (q.1 i, q.2 i)).2)
  finish q i := P.finish (q.1 i, q.2.1 i, q.2.2 i)

/-- The transcript of the copies, from the transcript of each. -/
def collate {r : ℕ} (t : Fin r → M₁ × M₂ × M₃) : (Fin r → M₁) × (Fin r → M₂) × (Fin r → M₃) :=
  (fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2)

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B]

/-- The probability that the keys differ. -/
def error : ℝ := (unif (A × B)).pr fun s => P.keyA s ≠ (P.run s).2

/-- The probability that an eavesdropper finds Bob's key. -/
def guessed (E : M₁ × M₂ × M₃ → K) : ℝ := (unif (A × B)).pr fun s => E (P.run s).1 = (P.run s).2

theorem law_unzip (r : ℕ) :
    (law fun s : Fin r → A × B => (fun i => (s i).1, fun i => (s i).2)) = unif ((Fin r → A) × (Fin r → B)) :=
  law_bijective (Equiv.arrowProdEquivProdArrow ..).bijective

theorem error_parallel (r : ℕ) : (P.parallel r).error ≤ r * P.error := by
  rw [error, ← pr_unif_comp (law_unzip r), unif_fun]
  refine (Law.pr_mono _ (E' := fun s : Fin r → A × B => ∃ i, P.keyA (s i) ≠ (P.run (s i)).2)
    fun s h => Function.ne_iff.1 h).trans ?_
  simpa using Law.pr_exists_le_card_mul_const ((unif (A × B)).iid (Fin r)) (p := P.error)
    (E := fun i s => P.keyA (s i) ≠ (P.run (s i)).2) fun i =>
    (Law.pr_pi_apply (fun _ : Fin r => unif (A × B)) i fun s => P.keyA s ≠ (P.run s).2).le

/-- A transcript is a puzzle, and Bob's key is its solution. -/
theorem guessed_parallel [DecidableEq K] (r : ℕ) (E) : (P.parallel r).guessed E =
    Puzzles.solveAllRate (law P.run) (fun q => decide (q.2 = q.1.2)) fun t : Fin r → _ => E (collate t) := by
  rw [guessed, ← pr_unif_comp (law_unzip r), Puzzles.solveAllRate, Law.iid, ← law_pi_eq_pi fun _ : Fin r => P.run,
    pr_law]
  exact Law.pr_congr _ fun s => funext_iff.trans (forall_congr' fun _ => decide_eq_true_iff.symm)

end

variable {α Q R : Type} [Coded Q] [Coded R] {A B M₁ M₂ M₃ K : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)]
  [∀ a, Coded (M₁ a)] [∀ a, Coded (M₂ a)] [∀ a, Coded (M₃ a)] [∀ a, Coded (K a)]

/-- The four steps take polynomial time with the oracle. -/
structure Efficient (e : α → Tree) (P : ∀ a, ThreeMessages (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a)) (O : α → Q → R) :
    Prop where
  first : OTime (ext e B) (fun p => (P p.1).first p.2) fun p => O p.1
  second : OTime (ext e fun a => A a × M₁ a) (fun p => (P p.1).second p.2) fun p => O p.1
  third : OTime (ext e fun a => B a × M₂ a) (fun p => (P p.1).third p.2) fun p => O p.1
  finish : OTime (ext e fun a => A a × M₁ a × M₃ a) (fun p => (P p.1).finish p.2) fun p => O p.1

variable {e : α → Tree} {O : α → Q → R} {P : ∀ a, ThreeMessages (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a)}

theorem Efficient.run (h : Efficient e P O) :
    OTime (ext e fun a => A a × B a) (fun p => (P p.1).run p.2) fun p => O p.1 := by
  obtain ⟨_, _, _, _⟩ := h
  oracletime

theorem Efficient.parallel (h : Efficient e P O) {r : α → ℕ} (hr : PTime e r) :
    Efficient e (fun a => (P a).parallel (r a)) O := by
  obtain ⟨_, _, _, _⟩ := h
  constructor <;> unfold ThreeMessages.parallel <;> oracletime

end ThreeMessages
end OneWayHelp
