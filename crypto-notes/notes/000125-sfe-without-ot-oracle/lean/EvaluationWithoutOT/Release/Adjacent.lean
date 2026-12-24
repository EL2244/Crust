import EvaluationWithoutOT.OneOracle.Distinguishing

/-!
# Privacy as a family of games (Definition 5.2)

A protocol hides the inputs of a finite function if finitely many games are secure, one for each party and each pair
of adjacent entries.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared Filter

variable {Q R : Type} {a b : ℕ} {f : Fin a → Fin b → ℕ} {O : Oracle} {T : ℕ → ℕ}

/-- Two entries `(x, y)` and `(x', y')` that should look the same to a party. -/
structure Adjacent (f : Fin a → Fin b → ℕ) where
  party : Party
  (x x' : Fin a)
  (y y' : Fin b)
  sameOutput : f x y = f x' y'
  sameInput : bif party then y = y' else x = x'

instance : Finite (Adjacent f) :=
  .of_injective (fun e => (e.party, e.x, e.x', e.y, e.y')) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

/-- The party has to tell the two entries apart. -/
def Adjacent.game (e : Adjacent f) (π : ℕ → QueryProtocol Q R ℕ) : Game Q R View Bool :=
  distinguishing π e.party (encode e.x, encode e.y) (encode e.x', encode e.y')

theorem hides_of_games {π : ℕ → QueryProtocol Q R ℕ} {o : Q → R} (secure : ∀ e : Adjacent f, (e.game π).Secure o O T) :
    WithSecurity O T fun κ D ε => ((π κ).run o).Hides f D ε := by
  refine (WithSecurity.all (fun e => (secure e).gap) fun _ _ _ _ _ le h => le_trans h le).mono
    (.of_forall fun κ D ε _ gap => ?_)
  -- The advantage is an absolute value, so each pair of entries is used in both orders.
  have both {μ ν : Law View} (h : (D.ex fun d => μ.pr (d · = true) - ν.pr (d · = true)) ≤ ε)
      (h' : (D.ex fun d => ν.pr (d · = true) - μ.pr (d · = true)) ≤ ε) : distinguishingAdvantage D μ ν ≤ ε := by
    rw [Law.ex_sub] at h h'
    rw [distinguishingAdvantage, Law.ex_sub]
    exact abs_sub_le_iff.2 ⟨h, h'⟩
  exact ⟨fun x y y' e => both (gap ⟨alice, x, x, y, y', e, rfl⟩) (gap ⟨alice, x, x, y', y, e.symm, rfl⟩),
    fun x x' y e => both (gap ⟨bob, x, x', y, y, e, rfl⟩) (gap ⟨bob, x', x, y, y, e.symm, rfl⟩)⟩

/-- With superpolynomial security, an efficient adversary has negligible advantage. -/
theorem WithSecurity.hides_negligibly {P : ℕ → Protocol ℕ} (h : WithSecurity O T fun κ D ε => (P κ).Hides f D ε)
    (hT : Superpolynomial T) (D : ℕ → Law (View → Bool)) (hD : EfficientAdversary .nonuniform O D) (c : ℕ) :
    ∀ᶠ κ : ℕ in atTop, (P κ).Hides f (D κ) (1 / (κ : ℝ) ^ c) :=
  h.efficient hT
    (fun _ _ _ _ le h => ⟨fun x y y' e => (h.1 x y y' e).trans le, fun x x' y e => (h.2 x x' y e).trans le⟩) hD c

end EvaluationWithoutOT
