import ConstantNoise.Decoding.Hybrids

/-!
# Testing a guess on the experiment

The solver has a matrix X and the sum y of some hidden rows. It guesses that the first row is hidden, and that one of
the next J rows is hidden too. The remaining *inner* rows go into A. Each of the J guesses is subtracted from y and
gives a row of Σ. A right guess leaves a sum of w inner rows. A wrong guess leaves a uniform vector, because it
involves a row that the experiment never sees.

At the same time the solver tests an equation ⟨x, r⟩ = b on the hidden inner rows. It adds a uniform vector u to the
rows in r, and b u to y. If the equation is false, then u spoils all the guesses.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {n k L J m w : ℕ}

/-- The first row, the guesses and the inner rows. -/
abbrev Place (J m : ℕ) : Type := Unit ⊕ Fin J ⊕ Fin m

abbrev first : Place J m := .inl ()
abbrev guess (j : Fin J) : Place J m := .inr (.inl j)
abbrev inner (i : Fin m) : Place J m := .inr (.inr i)

theorem combine_place {V : Type} [AddCommGroup V] [Module F2 V] (x : Place J m → F2) (X : Place J m → V) :
    combine x X = x first • X first + (combine (fun j => x (guess j)) (fun j => X (guess j)) +
      combine (fun i => x (inner i)) fun i => X (inner i)) := by
  simp [combine_eq_sum, Fintype.sum_sum_type]

/-- The hidden rows `x` are the first row, one guess and `w` inner rows. -/
def Good (w : ℕ) (x : Place J m → F2) : Prop :=
  x first = 1 ∧ (∃ j, (fun j => x (guess j)) = Pi.single j 1) ∧
    ∃ hidden : Fin w → Fin m, hidden.Injective ∧ (fun i => x (inner i)) = marks hidden

/-- The first row is not hidden, or an even number of the guesses is. -/
def Null (x : Place J m → F2) : Prop := x first = 0 ∨ ∑ j, x (guess j) = 0

/-- The rows for A and for Σ, with the equation `(r, b)`. -/
def question (r : Fin m → F2) (b : F2) (X : Place J m → Str k) (y u : Str k) : (Fin m → Str k) × (Fin J → Str k) :=
  (fun i => X (inner i) + r i • u, fun j => y + X first + b • u + X (guess j))

/-- Run the experiment on these rows, for a uniform u. -/
def ask (w : ℕ) (E : (Fin (n + L) → Str k) → Law Bool) (r : Fin m → F2) (b : F2) (X : Place J m → Str k) (y : Str k) :
    Law Bool :=
  (unif (Str k)).bind fun u => present w E (question r b X y u).1 (question r b X y u).2

/-- The coin for a uniform matrix with the hidden rows `x`. -/
def idealCoin (w : ℕ) (E : (Fin (n + L) → Str k) → Law Bool) (x : Place J m → F2) (r : Fin m → F2) (b : F2) : Law Bool :=
  (unif (Place J m → Str k)).bind fun X => ask w E r b X (combine x X)

variable {x : Place J m → F2} {r : Fin m → F2} {b : F2}

/-- The rows depend linearly on X and u. So to show that they are uniform, it is enough to reach every value. -/
def questionHom (k : ℕ) (x : Place J m → F2) (r : Fin m → F2) (b : F2) :
    (Place J m → Str k) × Str k →+ (Fin m → Str k) × (Fin J → Str k) :=
  .mk' (fun p => question r b p.1 (combine x p.1) p.2) fun p q => by
    have sum : combine x (p.1 + q.1) = combine x p.1 + combine x q.1 := combine_add x p.1 q.1
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;>
      simp only [question, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum, smul_add] <;> abel

theorem idealCoin_eq (E : (Fin (n + L) → Str k) → Law Bool) :
    idealCoin w E x r b = (law (questionHom k x r b)).bind fun p => present w E p.1 p.2 := by
  rw [law_prod]; rfl

/-- Shifting the first row, u and the guesses by multiples of one vector `d` shifts all the rows for Σ alike. -/
theorem questionHom_shift (I : Fin m → Str k) (G : Fin J → Str k) (d : Str k) (s₁ s₂ s₃ : F2) :
    questionHom k x r b
        (Sum.elim (fun _ => s₁ • d) (Sum.elim (fun j => G j + s₃ • d) fun i => I i + r i • s₂ • d), s₂ • d) =
      (I, fun j => G j + ((combine (fun j => x (guess j)) G + combine (fun i => x (inner i)) I) +
        (s₁ * (x first + 1) + s₂ * ((fun i => x (inner i)) ⬝ᵥ r + b) + s₃ * (∑ j, x (guess j) + 1)) • d)) := by
  refine Prod.ext (funext fun i => LinearBits.add_add_cancel_right (I i) _) (funext fun j => ?_)
  have guesses : (combine (fun j => x (guess j)) fun _ => s₃ • d) = (∑ j, x (guess j)) • s₃ • d := by
    rw [combine_eq_sum, sum_smul]
  show combine x _ + _ + _ + _ = _
  simp only [combine_place, Sum.elim_inl, Sum.elim_inr, combine_add, guesses, combine_smul _ r]
  funext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **A wrong guess or a false equation gives uniform rows.** From `J` guesses we get the hybrid with `J` uniform rows. -/
theorem idealCoin_wrong (E : (Fin (n + L) → Str k) → Law Bool) (le : m ≤ n)
    (wrong : Null x ∨ (fun i => x (inner i)) ⬝ᵥ r ≠ b) : idealCoin w E x r b = hybrid w E J := by
  obtain ⟨s₁, s₂, s₃, one⟩ : ∃ s₁ s₂ s₃ : F2,
      s₁ * (x first + 1) + s₂ * ((fun i => x (inner i)) ⬝ᵥ r + b) + s₃ * (∑ j, x (guess j) + 1) = 1 := by
    rcases wrong with (h | h) | h
    · exact ⟨1, 0, 0, by simp [h]⟩
    · exact ⟨0, 0, 1, by simp [h]⟩
    · exact ⟨0, 1, 0, by simp [F2.add_eq_one_iff.2 h]⟩
  rw [idealCoin_eq, law_of_surjective, present_uniform E le]
  rintro ⟨I, G⟩
  refine ⟨_, (questionHom_shift I G (combine (fun j => x (guess j)) G + combine (fun i => x (inner i)) I) s₁ s₂ s₃).trans ?_⟩
  simp only [one, one_smul, F2.module_add_self, add_zero]

/-- **A right guess with a true equation gives one more syndrome.** Here there are `J + 1` guesses, and only `J` of them give
uniform rows. So the coin tells two neighbouring hybrids apart. -/
theorem idealCoin_right (E : (Fin (n + L) → Str k) → Law Bool) (le : m ≤ n) (lt : J < L) {x : Place (J + 1) m → F2}
    (good : Good w x) (right : (fun i => x (inner i)) ⬝ᵥ r = b) : idealCoin w E x r b = hybrid w E J := by
  obtain ⟨one, ⟨j, hj⟩, hidden, inj, hi⟩ := good
  -- The right guess gives the sum of the hidden inner rows.
  have planted (p) : (questionHom k x r b p).2 j = ∑ i, (questionHom k x r b p).1 (hidden i) := by
    rw [← marks_combine, ← hi]
    show combine x p.1 + _ + _ + _ = combine _ fun i => p.1 (inner i) + r i • p.2
    rw [combine_place, one, hj, single_combine, combine_add, combine_smul, right, one_smul]
    funext c
    exact (show ∀ f g s u : F2, f + (g + s) + f + u + g = s + u by decide) _ _ _ _
  -- With the first row of X in its place, all the rows would be uniform.
  let others : (Place (J + 1) m → Str k) × Str k →+ (Fin m → Str k) × (Fin (J + 1) → Str k) :=
    .mk' (fun p => ((questionHom k x r b p).1, Function.update (questionHom k x r b p).2 j (p.1 first))) fun p q => by
      refine Prod.ext (by simp) (funext fun i => ?_)
      by_cases h : i = j <;> simp [h]
  have onto : Function.Surjective others := by
    rintro ⟨I, G⟩
    refine ⟨(Sum.elim (fun _ => G j) (Sum.elim (Function.update G j (combine (marks hidden) I)) I), 0),
      Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · show I i + r i • 0 = I i
      simp
    · show Function.update (fun i => combine x _ + G j + b • 0 + Function.update G j _ i) j (G j) i = G i
      by_cases h : i = j
      · rw [h, Function.update_self]
      · simp only [combine_place, Sum.elim_inl, Sum.elim_inr]
        simp [h, one, hj, hi, F2.module_add_self]
  rw [← present_planted E le lt inj j, ← law_of_surjective others onto, idealCoin_eq, law_bind, law_bind]
  refine Law.bind_congr _ fun p => congrArg _ ?_
  show _ = Function.update (Function.update (questionHom k x r b p).2 j _) j (∑ i, (questionHom k x r b p).1 (hidden i))
  rw [Function.update_idem, ← planted, Function.update_eq_self]

end ConstantNoise.Decoding
