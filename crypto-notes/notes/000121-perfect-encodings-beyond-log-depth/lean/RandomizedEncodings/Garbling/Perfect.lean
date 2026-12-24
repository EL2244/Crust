import RandomizedEncodings.Labels.Definitions
import Shared.Probability.Uniform

/-! # Perfect encodings between arbitrary types, and privacy by counting (Lemma 7.2)

Two functions of uniform coins have the same distribution when a permutation of the coins turns one into the other. We
argue with these permutations throughout. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Function

variable {X X' R R' A B B' : Type}

/-- The coins can be matched one to one so that `P` holds for each pair. -/
def Matched (P : R → R → Prop) : Prop := ∃ σ : Equiv.Perm R, ∀ r, P r (σ r)

namespace Matched

theorem mono {P Q : R → R → Prop} (h : Matched P) (hPQ : ∀ r r', P r r' → Q r r') : Matched Q :=
  let ⟨σ, h⟩ := h
  ⟨σ, fun r => hPQ _ _ (h r)⟩

/-- Coins may be matched in two stages. -/
theorem prod {P : R × R' → R × R' → Prop} (h : Matched fun r r' => Matched fun s s' => P (r, s) (r', s')) :
    Matched P := by
  obtain ⟨σ, h⟩ := h
  choose τ h using h
  exact ⟨σ.prodShear τ, fun r => h r.1 r.2⟩

theorem pi {β : Type} {R : β → Type} {P : ∀ b, R b → R b → Prop} (h : ∀ b, Matched (P b)) :
    Matched fun r r' : ∀ b, R b => ∀ b, P b (r b) (r' b) := by
  choose σ h using h
  exact ⟨Equiv.piCongrRight σ, fun r b => h b (r b)⟩

theorem of_equiv {P : R → R → Prop} (e : R' ≃ R) (h : Matched fun r r' => P (e r) (e r')) : Matched P :=
  let ⟨σ, h⟩ := h
  ⟨e.permCongr σ, fun r => by simpa using h (e.symm r)⟩

/-- An injective function of the coins matches any function that takes all of its values. -/
theorem of_injective [Finite R] {g g' : R → B} (hg : Injective g) (h : ∀ r, ∃ r', g r = g' r') :
    Matched fun r r' => g r = g' r' := by
  choose σ h using h
  exact ⟨.ofBijective σ (Finite.injective_iff_bijective.1 fun r s e => hg (by rw [h, h, e])), h⟩

theorem law_eq [Finite R] [Nonempty R] {g g' : R → B} (h : Matched fun r r' => g r = g' r') : law g = law g' :=
  let ⟨σ, h⟩ := h
  (law_congr h).trans (law_equiv σ g')

theorem of_law_eq [Finite R] [Nonempty R] {g g' : R → B} (h : law g = law g') : Matched fun r r' => g r = g' r' :=
  let ⟨σ, h⟩ := exists_perm_of_law_eq h
  ⟨σ, fun r => (h r).symm⟩

end Matched

/-- `g` is a perfect randomized encoding of `f`, with the given decoder. -/
structure Perfect (f : X → A) (g : X → R → B) (decode : B → A) : Prop where
  correct : ∀ x r, decode (g x r) = f x
  hides : ∀ x x', f x = f x' → Matched fun r r' => g x r = g x' r'

namespace Perfect

variable {f : X → A} {g : X → R → B} {decode : B → A}

theorem comp (h : Perfect f g decode) (π : X' → X) : Perfect (fun x => f (π x)) (fun x => g (π x)) decode :=
  ⟨fun _ => h.correct _, fun _ _ => h.hides _ _⟩

theorem rename_coins (h : Perfect f g decode) (e : R' ≃ R) : Perfect f (fun x r => g x (e r)) decode :=
  ⟨fun x _ => h.correct x _, fun x x' hx => .of_equiv e.symm (by simpa using h.hides x x' hx)⟩

/-- An encoding of an encoding of `f` is an encoding of `f`. -/
theorem trans {g' : X × R → R' → B'} {decode' : B' → B} (h : Perfect f g decode)
    (h' : Perfect (fun p : X × R => g p.1 p.2) g' decode') :
    Perfect f (fun x (r : R × R') => g' (x, r.1) r.2) fun w => decode (decode' w) where
  correct x r := by rw [h'.correct, h.correct]
  hides x x' hx := .prod ((h.hides x x' hx).mono fun r r' e => h'.hides (x, r) (x', r') e)

/-- An encoding is perfect if it consists of `f x` and of values that the coins mask completely. -/
theorem of_masked [Finite R] (masked : X → R → R) (simulate : A → R → B) (hmask : ∀ x, Injective (masked x))
    (hg : ∀ x r, g x r = simulate (f x) (masked x r)) (hdecode : ∀ a r, decode (simulate a r) = a) :
    Perfect f g decode where
  correct x r := by rw [hg, hdecode]
  hides x x' hx :=
    (Matched.of_injective (g' := masked x') (hmask x) fun r =>
      (Finite.injective_iff_surjective.1 (hmask x') (masked x r)).imp fun _ => Eq.symm).mono
        fun r r' e => by rw [hg, hg, hx, e]

end Perfect

/-- **Lemma 7.2.** At each state, the new labels range over the whole fibre of the decoder above the old labels. -/
theorem LabelEncoding.exists_coins {Y : Type} {m m' : ℕ} {ψ : Fin m → Y → F2} {φ : Fin m' → Y → F2}
    (E : LabelEncoding ψ φ) {y : Y} {pairs : Fin m → F2 × F2} {w : Fin m' → F2}
    (hw : E.decoder y w = labels ψ pairs y) : ∃ r, w = labels φ (E.encoder (pairs, r)) y := by
  -- Shifting the old labels and choosing the coins is injective, so by counting it reaches every string.
  let shifted (s : Fin m → F2) : Fin m → F2 × F2 := fun i => ((pairs i).1, (pairs i).2 + s i)
  let new (p : (Fin m → F2) × (Fin (m' - m) → F2)) := labels φ (E.encoder (shifted p.1, p.2)) y
  have decoded (p) : E.decoder y (new p) = labels ψ pairs y + p.1 :=
    (E.correct ..).trans (funext fun i => (add_assoc ..).symm)
  have injective : Injective new := by
    rintro ⟨s, r⟩ ⟨s', r'⟩ e
    obtain rfl : s = s' := add_left_cancel ((decoded (s, r)).symm.trans (e ▸ decoded (s', r')))
    exact Prod.ext rfl (E.injective y (shifted s) e)
  obtain ⟨⟨s, r⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card new).2
    ⟨injective, by simp [← pow_add, Nat.add_sub_cancel' E.le]⟩).2 w
  obtain rfl : s = 0 := by simpa [decoded] using hw
  exact ⟨r, by simp [new, shifted]⟩

/-- So the new labels reveal only the old labels and the decoder. If the decoder does not use the state, they reveal
nothing about the state. -/
theorem LabelEncoding.hides {Y : Type} {m m' : ℕ} {ψ : Fin m → Y → F2} {φ : Fin m' → Y → F2}
    (E : LabelEncoding ψ φ) {y y' : Y} {pairs pairs' : Fin m → F2 × F2} (hy : E.decoder y = E.decoder y')
    (h : labels ψ pairs y = labels ψ pairs' y') :
    (law fun r => labels φ (E.encoder (pairs, r)) y) = law fun r => labels φ (E.encoder (pairs', r)) y' :=
  (Matched.of_injective (E.injective y pairs) fun r => E.exists_coins (by rw [← hy, E.correct, h])).law_eq

end RandomizedEncodings
