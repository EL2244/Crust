import AnyHardCode.Calculus.Gadgets
import AnyHardCode.Calculus.Linear

/-! # Products of shares

A product of two shares vanishes unless both are nonzero, so it may be placed on the conjunction of their lines. This is
the paper's quadratic rule. Distributivity is its simplest case. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι ι' κ τ : Type} [Fintype ι] [Coded ι] [Fintype ι'] [Coded ι']
  [Fintype κ] [Coded κ] [Fintype τ] [Coded τ]

/-- Alice's offer for the products `c i * c j`. She does not know the other factor, so she answers for each value `γ` of it.
On the right rails, both lines get `R + c i * μ' j + μ i * c j + σ * c i * c j`, where `μ`, `μ'` and `R` are sharings of 0. -/
@[efficient] def productOffer (Ξ : Gate F ι) (Ξ' : Gate F τ) (one : ι → F) (factor : τ → Bool → ι) (σ : F) :
    Law (τ × Bool × F → F × F) :=
  (Ξ.sharings one 0).bind fun μ => (Ξ.sharings one 0).bind fun μ' =>
  (Ξ'.sharings (fun t => one (factor t true) * one (factor t false)) 0).bind fun R => .pure fun k =>
    cond k.2.1 (μ' (factor k.1 false) + k.2.2 * σ, R k.1 + k.2.2 * μ (factor k.1 true))
      (μ (factor k.1 true) + k.2.2 * σ, R k.1 + k.2.2 * μ' (factor k.1 false))

theorem Gate.sharings_zero_shift {X : Type} {Ξ : Gate F ι} {c : ι → F} (h : Ξ.Shares 0 c) (one : ι → F) {f g : (ι → F) → Law X}
    (same : ∀ c', f c' = g fun i => c i + c' i) : (Ξ.sharings one 0).bind f = (Ξ.sharings one 0).bind g := by
  rw [funext same, Gate.sharings_shift h, add_zero]

/-- Products of the shares of one gate, which has a sharing of 1. -/
@[efficient] def squares (Ξ : Gate F ι) (Ξ' : Gate F τ) (A : ι → Line F) (one : ι → F) (witness : Ξ.Shares 1 one)
    (factor : τ → Bool → ι)
    (maps : ∀ s c s' c', Ξ.Shares s c → Ξ.Shares s' c' → Ξ'.Shares (s * s') fun t => c (factor t true) * c' (factor t false)) :
    gate Ξ A ⊢ gate Ξ' fun t => ⋀ b, A (factor t b) :=
  standardRound Ξ (fun i => A i) _ one witness (fun k : τ × Bool × F => factor k.1 k.2.1) (productOffer Ξ Ξ' one factor)
    (fun u c r => (gate Ξ' fun t => ⋀ b, A (factor t b)).rewrite (u * u)⁻¹ 0 <|
      join Ξ' _ 0 fun t => join _ (fun b => A (factor t b)) 0 fun b => r (t, b, c (factor t !b)))
    (fun c h σ => by
      simp only [productOffer, Law.bind_map, Law.map_pure]
      refine Gate.sharings_zero_shift (c := fun i => σ * c i) (by simpa using h.mul σ) _ fun μ =>
        Gate.sharings_zero_shift (c := fun i => σ * c i) (by simpa using h.mul σ) _ fun μ' =>
        Gate.sharings_zero_shift (((maps _ _ _ _ h h).mul (-σ)).congr (by simp) fun _ => rfl) _ fun R =>
        congrArg _ (funext ?_)
      rintro ⟨t, _ | _, γ⟩ <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring)
    (fun u real c h σ o offered r holds d mem => by
      simp only [productOffer, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at offered
      obtain ⟨μ, hμ, μ', hμ', R, hR, rfl⟩ := offered
      have sharing := (((Gate.shares_of_mem (by simpa using maps _ _ _ _ witness witness) hR).add
        (maps _ _ _ _ h (Gate.shares_of_mem witness hμ'))).add (maps _ _ _ _ (Gate.shares_of_mem witness hμ) h)).add
        ((maps _ _ _ _ h h).mul σ)
      refine Line.Holds.rewrite (v := σ * (u * u)) (holds_join (sharing.congr (by ring) fun _ => rfl) fun t =>
        holds_join (Gate.shares_all.2 ?_) fun b => holds (t, b, c (factor t !b))) mem (by field)
      rintro (_ | _) <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] <;> ring)

/-- The gate that shares its secret once by `Ξ` and once by `Ξ'`. -/
@[efficient] def Gate.pair (Ξ : Gate F ι) (Ξ' : Gate F ι') : Gate F (ι ⊕ ι') :=
  Ξ.preimage (fun _ c i => c (.inl i)) (fun _ _ _ _ _ _ => rfl) ⊓ Ξ'.preimage (fun _ c i => c (.inr i)) fun _ _ _ _ _ _ => rfl

@[simp] theorem Gate.shares_pair {Ξ : Gate F ι} {Ξ' : Gate F ι'} {s : F} {c : ι ⊕ ι' → F} :
    (Ξ.pair Ξ').Shares s c ↔ (Ξ.Shares s fun i => c (.inl i)) ∧ Ξ'.Shares s fun i => c (.inr i) := Iff.rfl

open Classical in
/-- Adding inputs that the gate ignores. -/
@[efficient] def embed (Ξ : Gate F ι) (B : κ → Line F) (φ : ι → κ) (injective : Function.Injective φ) :
    (gate Ξ fun i => B (φ i)) ⊢ gate (Ξ.preimage (fun _ c i => c (φ i)) fun _ _ _ _ _ _ => rfl) B :=
  linear Ξ _ (fun i => i) φ (fun _ => 1) (fun i => .refl (B (φ i))) fun s c h => by simpa [injective.eq_iff] using h

/-- A conjunction of two gates as one gate. -/
@[efficient] def pairUp (Ξ : Gate F ι) (Ξ' : Gate F ι') (A : ι → Line F) (A' : ι' → Line F) :
    gate Ξ A ⋏ gate Ξ' A' ⊢ gate (Ξ.pair Ξ') (Sum.elim A A') :=
  let Θ (b : Bool) : Gate F (ι ⊕ ι') := cond b (Ξ.preimage (fun _ c i => c (.inl i)) fun _ _ _ _ _ _ => rfl)
    (Ξ'.preimage (fun _ c i => c (.inr i)) fun _ _ _ _ _ _ => rfl)
  inGate (.all F Bool) (Derivation.onBool (cond · (gate Ξ A) (gate Ξ' A')) (fun b => gate (Θ b) (Sum.elim A A'))
    (embed Ξ (Sum.elim A A') .inl Sum.inl_injective) (embed Ξ' (Sum.elim A A') .inr Sum.inr_injective)) ≫
  flatten (.all F Bool) Θ (fun _ => Sum.elim A A') _ (fun k => k.elim (fun _ => true) fun _ => false) (fun k => k)
    fun s c c' same h => by
      simp only [Gate.shares_all.1 same] at h
      exact ⟨h true, h false⟩

open Classical in
/-- Products of a share of one gate and a share of another. -/
@[efficient] def products (Ξ : Gate F ι) (Ξ' : Gate F ι') (Θ : Gate F τ) (A : ι → Line F) (A' : ι' → Line F) (l : τ → ι)
    (r : τ → ι') (maps : ∀ s c s' c', Ξ.Shares s c → Ξ'.Shares s' c' → Θ.Shares (s * s') fun t => c (l t) * c' (r t)) :
    gate Ξ A ⋏ gate Ξ' A' ⊢ gate Θ fun t => A (l t) ⋏ A' (r t) :=
  pairUp Ξ Ξ' A A' ≫
  if witness : (Ξ.pair Ξ').Shares 1 (Ξ.pair Ξ').witness then
    (squares _ Θ (Sum.elim A A') _ witness (fun t b => cond b (.inl (l t)) (.inr (r t))) fun _ _ _ _ h h' =>
      maps _ _ _ _ (Gate.shares_pair.1 h).1 (Gate.shares_pair.1 h').2).cast rfl
      (congrArg (gate Θ) (funext fun t => congrArg Line.all (funext fun b => by cases b <;> rfl)))
  else absent _ _ _ fun _ _ h => by_contra fun real => witness (Gate.shares_witness h real)

/-- The gate whose sharings are those that the given terms take to sharings for `Θ`. -/
@[efficient] def Gate.sumsOf {τ : Type} [Fintype τ] [Coded τ] [DecidableEq κ] (Θ : Gate F κ) (source : τ → ι) (target : τ → κ)
    (coef : τ → F) : Gate F ι :=
  Θ.preimage (fun _ c k => ∑ t, if target t = k then coef t * c (source t) else 0) fun a _ c _ c' k => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring

theorem Gate.shares_sumsOf [DecidableEq κ] {Θ : Gate F κ} {source : τ → ι} {target : τ → κ} {coef : τ → F} {s : F} {c : ι → F} :
    (Θ.sumsOf source target coef).Shares s c ↔ Θ.Shares s fun k => ∑ t, if target t = k then coef t * c (source t) else 0 :=
  Iff.rfl

/-- **The quadratic rule.** Each term `t` moves a multiple of the product of the shares `l t` and `r t` to the input
`target t`, whose line must follow from their two lines. -/
@[efficient] def quadratic [DecidableEq κ] (Ξ : Gate F ι) (Ξ' : Gate F ι') (Θ : Gate F κ) {A : ι → Line F} {A' : ι' → Line F}
    {B : κ → Line F} (l : τ → ι) (r : τ → ι') (target : τ → κ) (coef : τ → F) (d : ∀ t, A (l t) ⋏ A' (r t) ⊢ B (target t))
    (maps : ∀ s c s' c', Ξ.Shares s c → Ξ'.Shares s' c' →
      Θ.Shares (s * s') fun k => ∑ t, if target t = k then coef t * (c (l t) * c' (r t)) else 0) :
    gate Ξ A ⋏ gate Ξ' A' ⊢ gate Θ B :=
  products Ξ Ξ' (Θ.sumsOf (fun t => t) target coef) A A' l r maps ≫ linear _ Θ (fun t => t) target coef d fun _ _ h => h

/-- **Distributing** a conjunction over a gate, one conjunct to each input. -/
@[efficient] def distribute (Ξ : Gate F ι) (B A : ι → Line F) : (⋀ i, B i) ⋏ gate Ξ A ⊢ gate Ξ fun i => B i ⋏ A i :=
  products (.all F ι) Ξ Ξ (fun i => B i) A (fun i => i) (fun i => i) fun s c _ _ same h => by
    simpa only [Gate.shares_all.1 same] using h.mul s

variable {Γ Θ : Line F}

/-- Derivations inside a gate may use a line that is known outside it. -/
@[efficient] def usingIn (Ξ : Gate F ι) {A B : ι → Line F} (d : ∀ i, Γ ⋏ A i ⊢ B i) : Γ ⋏ gate Ξ A ⊢ gate Ξ B :=
  inAnd (each fun _ : ι => .refl Γ) (.refl _) ≫ distribute Ξ (fun _ => Γ) A ≫ inGate Ξ d

/-- Case analysis, with a line that is known in every case. -/
@[efficient] def usingCases {A : ι → Line F} (d : ∀ i, Γ ⋏ A i ⊢ Θ) : Γ ⋏ (⋁ i, A i) ⊢ Θ := usingIn _ d ≫ contract ι Θ

/-- The same for two cases. -/
@[efficient] def usingEither {A B : Line F} (d : Γ ⋏ A ⊢ Θ) (d' : Γ ⋏ B ⊢ Θ) : Γ ⋏ (A ⋎ B) ⊢ Θ :=
  usingCases (Derivation.onBool (fun b => Γ ⋏ cond b A B) (fun _ => Θ) d d')

end AnyHardCode
