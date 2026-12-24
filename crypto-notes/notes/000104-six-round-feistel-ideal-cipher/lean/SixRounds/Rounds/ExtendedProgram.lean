import SixRounds.Rounds.Extension
import SixRounds.Simulators.Efficient

/-!
# A program for the longer construction

The program takes a seed for the further rounds from its coins. It answers the queries to these rounds itself, and passes the
others to the program for the shorter construction, to which it shows the cipher with the further rounds undone.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

namespace Program

section
variable {Q Q' R K X α : Type} {m c : ℕ}

/-- The first `m` coins. -/
def seed (ρ : Str (m + c)) : Str m := fun i => ρ (i.castAdd c)

/-- The other coins. -/
def otherCoins (ρ : Str (m + c)) : Str c := fun i => ρ (i.natAdd m)

theorem law_seed_otherCoins : (law fun ρ : Str (m + c) => (seed ρ, otherCoins ρ)) = unif _ :=
  law_bijective (Fin.appendEquiv m c).symm.bijective

/-- A query and its answer, with the further rounds undone. -/
def innerEntry (ψ : K → Equiv.Perm X) (p : (K × Bool × X) × X) : (K × Bool × X) × X :=
  (innerQuery ψ p.1, outerAnswer ψ⁻¹ (innerQuery ψ p.1) p.2)

variable (σ : Program Q R (K × Bool × X) X) (old : Q' → Option Q) (new : Str m → Q' → R) (ψ : Str m → K → Equiv.Perm X)

/-- What the program for the shorter construction has seen. -/
def innerView (v : Str (m + c) × List Q' × List ((K × Bool × X) × X)) : Str c × List Q × List ((K × Bool × X) × X) :=
  (otherCoins v.1, v.2.1.filterMap old, v.2.2.map (innerEntry (ψ (seed v.1))))

/-- The program for the longer construction. -/
@[reducible] def extend : Program Q' R (K × Bool × X) X where
  coins := m + σ.coins
  budget := σ.budget
  ask v := (v.2.1.getLast?.bind old).bind fun _ => (σ.ask (innerView old ψ v)).map (innerQuery (ψ (seed v.1))⁻¹)
  answer v :=
    v.2.1.getLast?.elim (σ.answer (innerView old ψ v)) (together old (new (seed v.1)) fun _ => σ.answer (innerView old ψ v))

variable (f : K × Bool × X → X) (ρ : Str (m + σ.coins)) (zs : List Q') (τ : List ((K × Bool × X) × X))

/-- A query to a further round needs no query to the cipher. -/
theorem extend_stored_new {z' : Q'} (h : old z' = none) : (σ.extend old new ψ).stored f ρ (zs ++ [z']) τ = τ := by
  unfold stored
  cases (σ.extend old new ψ).budget - τ.length <;> simp [consult, h]

/-- On any other query the two programs consult their ciphers in step. -/
theorem extend_stored_old {z' : Q'} {z : Q} (h : old z' = some z) :
    ((σ.extend old new ψ).stored f ρ (zs ++ [z']) τ).map (innerEntry (ψ (seed ρ))) =
      σ.stored (followedBy (ψ (seed ρ))⁻¹ f) (otherCoins ρ) (zs.filterMap old ++ [z]) (τ.map (innerEntry (ψ (seed ρ)))) := by
  simp only [stored, List.length_map]
  generalize σ.budget - τ.length = j
  induction j generalizing τ with
  | zero => rfl
  | succ j ih =>
    cases ask : σ.ask (otherCoins ρ, zs.filterMap old ++ [z], τ.map (innerEntry (ψ (seed ρ)))) with
    | none => simp [consult, h, innerView, ask]
    | some x =>
      have : innerEntry (ψ (seed ρ)) (innerQuery (ψ (seed ρ))⁻¹ x, f (innerQuery (ψ (seed ρ))⁻¹ x)) =
          (x, followedBy (ψ (seed ρ))⁻¹ f x) := by simp [innerEntry, followedBy]
      simp [consult, h, innerView, ask, ih, this]

/-- So the distinguisher has the same output as the shortened one has against `σ`. -/
theorem extend_run (D : QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) α) :
    (σ.extend old new ψ).simulator.run f D (ρ, zs, τ) =
      σ.simulator.run (followedBy (ψ (seed ρ))⁻¹ f) (shorten old (new (seed ρ)) (ψ (seed ρ)) D)
        (otherCoins ρ, zs.filterMap old, τ.map (innerEntry (ψ (seed ρ)))) := by
  induction D generalizing zs τ with
  | ret a => rfl
  | ask z k ih =>
    obtain x | z' := z
    · refine (ih _ zs τ).trans ?_
      conv_lhs => rw [← followedBy_inv (ψ (seed ρ)) f x]
      rfl
    · refine ((σ.extend old new ψ).run_ask_inr f z' k ρ zs τ).trans ((ih _ _ _).trans ?_)
      rw [shorten]
      cases h : old z' with
      | none => simp [extend_stored_new σ old new ψ f ρ zs τ h, together, h]
      | some z =>
        refine Eq.trans ?_ (σ.run_ask_inr _ z _ _ _ _).symm
        simp [extend_stored_old σ old new ψ f ρ zs τ h, together, innerView, h]

/-- And the two programs make equally many queries. -/
theorem extend_queries (D : QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) α) :
    (σ.extend old new ψ).simulator.queries f D (ρ, zs, τ) =
      σ.simulator.queries (followedBy (ψ (seed ρ))⁻¹ f) (shorten old (new (seed ρ)) (ψ (seed ρ)) D)
        (otherCoins ρ, zs.filterMap old, τ.map (innerEntry (ψ (seed ρ)))) := by
  induction D generalizing zs τ with
  | ret a => rfl
  | ask z k ih =>
    obtain x | z' := z
    · refine (ih _ zs τ).trans ?_
      conv_lhs => rw [← followedBy_inv (ψ (seed ρ)) f x]
      rfl
    · refine ((σ.extend old new ψ).queries_ask_inr f z' k ρ zs τ).trans ((congrArg (_ + ·) (ih _ _ _)).trans ?_)
      rw [shorten]
      cases h : old z' with
      | none => simp [extend_stored_new σ old new ψ f ρ zs τ h, together, h]
      | some z =>
        refine Eq.trans ?_ (σ.queries_ask_inr _ z _ _ _ _).symm
        simp [← extend_stored_old σ old new ψ f ρ zs τ h, together, innerView, h]

/-- The program draws a seed and then behaves like `σ` with the further rounds undone. -/
theorem extend_ideal (D : QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) Bool) :
    ((σ.extend old new ψ).simulator.init.pr fun s => (σ.extend old new ψ).simulator.run f D s = true) =
      (unif (Str m)).ex fun ω => σ.simulator.init.pr fun s =>
        σ.simulator.run (followedBy (ψ ω)⁻¹ f) (shorten old (new ω) (ψ ω) D) s = true := by
  refine Eq.trans ?_ ((pr_unif_comp law_seed_otherCoins _).trans (pr_unif_prod fun p : Str m × Str σ.coins =>
    σ.simulator.run (followedBy (ψ p.1)⁻¹ f) (shorten old (new p.1) (ψ p.1) D) (p.2, [], []) = true))
  exact (unif (Str (m + σ.coins))).pr_congr fun ρ => Eq.congr_left (extend_run σ old new ψ f ρ [] [] D)

end

/-- The longer program is efficient if the further rounds can be computed from the seed, in both directions. -/
theorem IsEfficient.extend {α : Type} [Coded α] {Q Q' R K X : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (Q' a)]
    [∀ a, Coded (R a)] [∀ a, Coded (K a)] [∀ a, Coded (X a)] {σ : ∀ a, Program (Q a) (R a) (K a × Bool × X a) (X a)}
    (h : IsEfficient σ) {m : α → ℕ} {old : ∀ a, Q' a → Option (Q a)} {new : ∀ a, Str (m a) → Q' a → R a}
    {ψ : ∀ a, Str (m a) → K a → Equiv.Perm (X a)} (hm : PTime enc m) (hold : PTime (ext enc Q') fun p => old p.1 p.2)
    (hnew : PTime (ext enc fun a => Str (m a) × Q' a) fun p => new p.1 p.2.1 p.2.2)
    (forward : PTime (ext enc fun a => Str (m a) × K a × X a) fun p => ψ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (backward : PTime (ext enc fun a => Str (m a) × K a × X a) fun p => (ψ p.1 p.2.1 p.2.2.1).symm p.2.2.2) :
    IsEfficient fun a => (σ a).extend (old a) (new a) (ψ a) := by
  have coins := h.coins.ptime
  have ask := efficient_iff.1 h.ask
  have answer := efficient_iff.1 h.answer
  refine ⟨PTime.polyTime (by dsimp only; ptime), h.budget, efficient_iff.2 ?_, efficient_iff.2 ?_⟩
  all_goals
    dsimp only
    unfold innerView innerEntry
    try unfold together
    unfold innerQuery outerAnswer seed otherCoins
    simp only [Pi.inv_apply, Equiv.Perm.inv_def, Equiv.symm_symm, ← List.head?_reverse]
    ptime

end Program

end SixRounds
