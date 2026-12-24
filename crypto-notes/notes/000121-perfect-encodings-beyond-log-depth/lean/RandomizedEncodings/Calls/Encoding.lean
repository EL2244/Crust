import RandomizedEncodings.Calls.Depth

/-!
# Calls and their encodings (Definition 7.1, Lemma 7.3 (a) and (b))

The encoder does not know the state `y`. It chooses functions of `y` from a prescribed set, and the decoder obtains
their values at `y`. We take that set itself as the functionality, where the paper parametrizes it by arguments, and we
let the encoder read the chosen functions at any fixed states. Then a label of `ψ + 1` is literally a label of `ψ`, a
lookup is literally a polynomial call, and no table ever has to be translated. `Labels.FromCalls` converts back to the
paper's pairs.
-/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- A functionality whose results are indexed by `ι` is the set of maps from states to results that the encoder may
choose. -/
abbrev Functionality (Y ι : Type) : Type := Set (Y → ι → F2)

/-- An encoder turns its choice for one functionality, and coins indexed by `ρ`, into a choice for another. -/
abbrev Encoder (Y ι ρ κ : Type) : Type := (Y → ι → F2) → (ρ → F2) → Y → κ → F2

variable {X Y ι κ μ ρ ρ' : Type} {A : Functionality Y ι} {A' : Functionality Y κ} {A'' : Functionality Y μ}
  {T T' D D' e : ℕ}

/-- `E` and `d` are an encoding with public state of `A` by `A'`. -/
structure IsEncoding (A : Functionality Y ι) (A' : Functionality Y κ) (E : Encoder Y ι ρ κ)
    (d : Y → (κ → F2) → ι → F2) : Prop where
  card_coins : Nat.card ι + Nat.card ρ = Nat.card κ
  mem : ∀ a ∈ A, ∀ r, E a r ∈ A'
  correct : ∀ a ∈ A, ∀ r y, d y (E a r y) = a y
  injective : ∀ a ∈ A, ∀ y r r', E a r y = E a r' y → r = r'

/-- What an encoder reads: the results that its choice would have at any fixed state, and its coins. -/
def encoderInputs (Y ι ρ : Type) : Set ((Y → ι → F2) × (ρ → F2) → F2) :=
  {w | (∃ y i, w = fun p => p.1 y i) ∨ ∃ c, w = fun p => p.2 c}

theorem HasDepth.argument (y : Y) (i : ι) : HasDepth (encoderInputs Y ι ρ) e fun p => p.1 y i :=
  .input (.inl ⟨y, i, rfl⟩)

theorem HasDepth.coin (c : ρ) : HasDepth (encoderInputs Y ι ρ) e fun p => p.2 c := .input (.inr ⟨c, rfl⟩)

/-- At each fixed state, each new result has depth at most `T` in what the encoder reads. -/
def EncoderDepth (E : Encoder Y ι ρ κ) (T : ℕ) : Prop :=
  ∀ y j, HasDepth (encoderInputs Y ι ρ) T fun p => E p.1 p.2 y j

theorem EncoderDepth.mono {E : Encoder Y ι ρ κ} (h : EncoderDepth E T) (hT : T ≤ T') : EncoderDepth E T' :=
  fun y j => (h y j).mono hT

theorem EncoderDepth.apply {E : Encoder Y ι ρ κ} (h : EncoderDepth E T) {S : Set (X → F2)} {a : X → Y → ι → F2}
    {r : X → ρ → F2} (ha : ∀ y i, HasDepth S e fun x => a x y i) (hr : ∀ c, HasDepth S e fun x => r x c) (y : Y)
    (j : κ) : HasDepth S (e + T) fun x => E (a x) (r x) y j :=
  (h y j).subst (fun x => (a x, r x)) <| by
    rintro _ (⟨y, i, rfl⟩ | ⟨c, rfl⟩)
    exacts [ha y i, hr c]

/-- `A` has an encoding by `A'` whose decoder does not use the state, with encoder depth `T` and decoder depth `D`. -/
def Encodes (A : Functionality Y ι) (A' : Functionality Y κ) (T D : ℕ) : Prop :=
  ∃ (ρ : Type) (_ : Finite ρ) (E : Encoder Y ι ρ κ) (d : (κ → F2) → ι → F2),
    IsEncoding A A' E (fun _ => d) ∧ EncoderDepth E T ∧ HasMapDepth d D

/-- Composition. The last results determine the middle ones, hence the first coins, hence the second coins. -/
theorem IsEncoding.trans [Finite ρ] [Finite ρ'] {E : Encoder Y ι ρ κ} {E' : Encoder Y κ ρ' μ}
    {d : Y → (κ → F2) → ι → F2} {d' : Y → (μ → F2) → κ → F2} (h : IsEncoding A A' E d) (h' : IsEncoding A' A'' E' d') :
    IsEncoding A A'' (fun a (r : ρ ⊕ ρ' → F2) => E' (E a fun c => r (.inl c)) fun c => r (.inr c))
      fun y w => d y (d' y w) where
  card_coins := by rw [Nat.card_sum, ← add_assoc, h.card_coins, h'.card_coins]
  mem a ha r := h'.mem _ (h.mem a ha _) _
  correct a ha r y := by rw [h'.correct _ (h.mem a ha _), h.correct a ha]
  injective a ha y r r' e := by
    have middle := congrArg (d' y) e
    rw [h'.correct _ (h.mem a ha _), h'.correct _ (h.mem a ha _)] at middle
    have first := h.injective a ha y _ _ middle
    rw [first] at e
    have second := h'.injective _ (h.mem a ha _) y _ _ e
    exact funext (Sum.rec (congrFun first) (congrFun second))

/-- A list of functionalities, side by side. -/
def sideBySide {β : Type} {ι : β → Type} (A : ∀ b, Functionality Y (ι b)) : Functionality Y (Σ b, ι b) :=
  {a | ∀ b, (fun y i => a y ⟨b, i⟩) ∈ A b}

namespace Encodes

theorem mono (h : Encodes A A' T D) (hT : T ≤ T') (hD : D ≤ D') : Encodes A A' T' D' :=
  let ⟨ρ, hρ, E, d, h, hE, hd⟩ := h
  ⟨ρ, hρ, E, d, h, hE.mono hT, hd.mono hD⟩

theorem card_le (h : Encodes A A' T D) : Nat.card ι ≤ Nat.card κ :=
  let ⟨_, _, _, _, h, _⟩ := h
  Nat.le.intro h.card_coins

/-- **Lemma 7.3 (b)**, composition. -/
theorem trans (h : Encodes A A' T D) (h' : Encodes A' A'' T' D') : Encodes A A'' (T + T') (D + D') := by
  obtain ⟨ρ, _, E, d, h, hE, hd⟩ := h
  obtain ⟨ρ', _, E', d', h', hE', hd'⟩ := h'
  refine ⟨ρ ⊕ ρ', inferInstance, _, _, h.trans h', ?_, (hd.comp hd').mono (by omega)⟩
  exact fun y j => (hE'.apply (hE.apply (e := 0) HasDepth.argument fun c => .coin (Sum.inl c))
    (fun c => .coin (Sum.inr c)) y j).mono (by omega)

/-- Renaming the results, and allowing the encoder more choices, cost nothing. -/
theorem rename (e : κ ≃ ι) (h : ∀ a ∈ A, (fun y j => a y (e j)) ∈ A') : Encodes A A' T D :=
  ⟨Fin 0, inferInstance, fun a _ y j => a y (e j), fun w i => w (e.symm i),
    ⟨by simp [Nat.card_congr e], fun a ha _ => h a ha, by simp, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩,
    fun y j => .argument y (e j), fun _ => .coord _⟩

/-- **Lemma 7.3 (a)**, concatenation. -/
theorem concat {β : Type} [Finite β] {ι κ : β → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
    {A : ∀ b, Functionality Y (ι b)} {A' : ∀ b, Functionality Y (κ b)} (h : ∀ b, Encodes (A b) (A' b) T D) :
    Encodes (sideBySide A) (sideBySide A') T D := by
  have := Fintype.ofFinite β
  choose ρ _ E d h hE hd using h
  refine ⟨Σ b, ρ b, inferInstance, fun a r y j => E j.1 (fun y i => a y ⟨j.1, i⟩) (fun c => r ⟨j.1, c⟩) y j.2,
    fun w i => d i.1 (fun j => w ⟨i.1, j⟩) i.2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Nat.card_sigma, ← Finset.sum_add_distrib, (h _).card_coins]
  · exact fun a ha r b => (h b).mem _ (ha b) fun c => r ⟨b, c⟩
  · exact fun a ha r y => funext fun i => congrFun ((h i.1).correct _ (ha i.1) (fun c => r ⟨i.1, c⟩) y) i.2
  · intro a ha y r r' e
    funext ⟨b, c⟩
    exact congrFun ((h b).injective _ (ha b) y (fun c => r ⟨b, c⟩) (fun c => r' ⟨b, c⟩)
      (funext fun j => congrFun e ⟨b, j⟩)) c
  · exact fun y j => ((hE j.1).apply (e := 0) (fun y i => .argument y (Sigma.mk j.1 i))
      (fun c => .coin (Sigma.mk j.1 c)) y j.2).mono (by omega)
  · exact fun i => ((hd i.1).apply (e := 0) (fun j => .coord (Sigma.mk i.1 j)) i.2).mono (by omega)

end Encodes

end RandomizedEncodings
