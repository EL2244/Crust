import RandomizedEncodings.Stacking.Cells

/-!
# Linear encodings with public state

In Proposition 8.3 (a) the decoder is given the values of the symbols. In return the encoder and the decoder are linear.
Such encodings obey the rules of Lemma 7.3.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity

variable {X Y Ω ι ι' κ κ' μ : Type} {q : Ω → Y → F2} {D D' : ℕ}

/-- `A` has a linear encoding by `A'` whose decoder also reads the symbols `q`, and has depth `D` in the symbols and the
results together. -/
def LinearlyEncodes (q : Ω → Y → F2) (A : Functionality Y ι) (A' : Functionality Y κ) (D : ℕ) : Prop :=
  ∃ (ρ : Type) (_ : Finite ρ) (E : Encoder Y ι ρ κ) (d : (Ω → F2) → (κ → F2) → ι → F2),
    IsEncoding A A' E (fun y => d (q · y)) ∧ (∀ a a' r r', E (a + a') (r + r') = E a r + E a' r') ∧
    (∀ x w w', d x (w + w') = d x w + d x w') ∧
    HasMapDepth (fun w : Ω ⊕ κ → F2 => d (fun ω => w (.inl ω)) fun j => w (.inr j)) D

theorem table_add {α : Type} (address : Y → α) (f g : Y → F2) (t : α) :
    table address (fun y => f y + g y) t = table address f t + table address g t :=
  congrFun (Function.extend_add address f g 0 0) t

/-- A linear form in at most `2 ^ n` quantities has depth `n` in them. -/
theorem form_depth [Finite Ω] {S : Set (X → F2)} {n : ℕ} (f : (Ω → F2) →ₗ[F2] F2) (hΩ : Nat.card Ω ≤ 2 ^ n)
    {x : X → Ω → F2} (hx : ∀ ω, HasDepth S 0 fun z => x z ω) : HasDepth S n fun z => f (x z) :=
  ((HasMapDepth.of_linear (LinearMap.pi fun _ : Unit => f) hΩ).apply hx ()).mono (by omega)

namespace LinearlyEncodes

variable {A : Functionality Y ι} {A' : Functionality Y κ}

theorem mono (h : LinearlyEncodes q A A' D) (hD : D ≤ D') : LinearlyEncodes q A A' D' :=
  let ⟨ρ, hρ, E, d, h, hE, hd, depth⟩ := h
  ⟨ρ, hρ, E, d, h, hE, hd, depth.mono hD⟩

theorem rename (e : κ ≃ ι) (C : ι → Call Y) : LinearlyEncodes q (calls C) (calls fun j => C (e j)) 0 :=
  ⟨Fin 0, inferInstance, fun a _ y j => a y (e j), fun _ w i => w (e.symm i),
    ⟨by simp [Nat.card_congr e], fun _ ha _ j => ha (e j), by simp, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => .coord _⟩

theorem trans {A'' : Functionality Y μ} (h : LinearlyEncodes q A A' D) (h' : LinearlyEncodes q A' A'' D') :
    LinearlyEncodes q A A'' (D' + D) := by
  obtain ⟨ρ, _, E, d, h, hE, hd, depth⟩ := h
  obtain ⟨ρ', _, E', d', h', hE', hd', depth'⟩ := h'
  refine ⟨ρ ⊕ ρ', inferInstance, _, fun x w => d x (d' x w), h.trans h', fun a a' r r' => ?_,
    fun x w w' => by simp only [hd', hd], ?_⟩
  · simp only [← hE', ← hE]
    rfl
  · refine depth.apply (a := fun w : Ω ⊕ μ → F2 =>
      Sum.elim (fun ω => w (.inl ω)) (d' (fun ω => w (.inl ω)) fun j => w (.inr j))) ?_
    rintro (ω | j)
    exacts [.coord _, depth' j]

theorem both [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] {B : Functionality Y ι'} {ω : κ → Ω} {ω' : κ' → Ω}
    (h : LinearlyEncodes q A (calls fun j => label (q (ω j))) D)
    (h' : LinearlyEncodes q B (calls fun j => label (q (ω' j))) D) :
    LinearlyEncodes q (both A B) (calls fun j => label (q (Sum.elim ω ω' j))) D := by
  obtain ⟨ρ, _, E, d, h, hE, hd, depth⟩ := h
  obtain ⟨ρ', _, E', d', h', hE', hd', depth'⟩ := h'
  refine ⟨ρ ⊕ ρ', inferInstance,
    fun a r y => Sum.elim (E (fun y i => a y (.inl i)) (fun c => r (.inl c)) y)
      (E' (fun y i => a y (.inr i)) (fun c => r (.inr c)) y),
    fun x w => Sum.elim (d x fun j => w (.inl j)) (d' x fun j => w (.inr j)), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Nat.card_sum, ← h.card_coins, ← h'.card_coins]
    omega
  · rintro a ha r (j | j)
    exacts [h.mem _ ha.1 _ j, h'.mem _ ha.2 _ j]
  · exact fun a ha r y => funext fun
      | .inl i => congrFun (h.correct _ ha.1 (fun c => r (.inl c)) y) i
      | .inr i => congrFun (h'.correct _ ha.2 (fun c => r (.inr c)) y) i
  · intro a ha y r r' e
    obtain ⟨left, right⟩ := Sum.elim_eq_iff.1 e
    exact funext (Sum.rec (congrFun (h.injective _ ha.1 y _ _ left)) (congrFun (h'.injective _ ha.2 y _ _ right)))
  · exact fun a a' r r' => funext fun y => funext fun
      | .inl j => congrFun (congrFun (hE (fun y i => a y (.inl i)) _ (fun c => r (.inl c)) _) y) j
      | .inr j => congrFun (congrFun (hE' (fun y i => a y (.inr i)) _ (fun c => r (.inr c)) _) y) j
  · exact fun x w w' => funext fun
      | .inl i => congrFun (hd x (fun j => w (.inl j)) fun j => w' (.inl j)) i
      | .inr i => congrFun (hd' x (fun j => w (.inr j)) fun j => w' (.inr j)) i
  · rintro (i | i)
    · exact (depth.apply (e := 0) (fun j => .coord (Sum.map id (Sum.inl (β := κ')) j)) i).mono (by omega)
    · exact (depth'.apply (e := 0) (fun j => .coord (Sum.map id (Sum.inr (α := κ)) j)) i).mono (by omega)

end LinearlyEncodes

end RandomizedEncodings.Stacking
