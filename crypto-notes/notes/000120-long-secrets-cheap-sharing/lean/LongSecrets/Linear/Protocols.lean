import LongSecrets.Linear.Schemes
/-!
# Multilinear CDS protocols in terms of linear algebra
-/
noncomputable section
namespace LongSecrets
open Finset Module

/-- A multilinear CDS protocol with secret length `L`, in which server `i` holds an element of `X i`. -/
structure LinearProtocol (F : Type) [Field F] (L : ℕ) {ι : Type} (X : ι → Type) where
  Coins : Type
  Message : ι → Type
  [groupCoins : AddCommGroup Coins] [moduleCoins : Module F Coins] [finiteCoins : Finite Coins]
  [groupMessage : ∀ i, AddCommGroup (Message i)] [moduleMessage : ∀ i, Module F (Message i)]
  [finiteMessage : ∀ i, Finite (Message i)]
  encode : ∀ i, X i → (Fin L → F) × Coins →ₗ[F] Message i

namespace LinearProtocol
attribute [instance] groupCoins moduleCoins finiteCoins groupMessage moduleMessage finiteMessage
variable {F ι κ : Type} [Field F] {L : ℕ} {X : ι → Type} {Y : κ → Type}

/-- The number of field elements that a server sends. -/
def size (π : LinearProtocol F L X) (i : ι) : ℕ := finrank F (π.Message i)

/-- Where `f` is true, zero messages mean a zero secret. Where it is false, they are consistent with every secret. -/
structure IsFor (π : LinearProtocol F L X) (f : (∀ i, X i) → Bool) : Prop where
  reveals : ∀ x, f x = true → ∀ s r, (∀ i, π.encode i (x i) (s, r) = 0) → s = 0
  hides : ∀ x, f x = false → ∀ s, ∃ r, ∀ i, π.encode i (x i) (s, r) = 0

variable [Fintype κ] (π : LinearProtocol F L Y) (server : κ → ι) (input : ∀ t, X (server t) → Y t)

/-- Give the role `t` in the protocol `π` to `server t`, which works out the role's input from its own. -/
def assign : LinearProtocol F L X where
  Coins := π.Coins
  Message i := ∀ t : {t // server t = i}, π.Message t
  encode _ a := LinearMap.pi fun t => π.encode t (input t (t.2.symm ▸ a))

theorem size_assign [DecidableEq ι] (i : ι) : (π.assign server input).size i = ∑ t, if server t = i then π.size t else 0 := by
  rw [← sum_filter, sum_subtype (p := (server · = i)) (F := inferInstance) _ (by simp)]
  exact finrank_pi_fintype F (M := fun t : {t // server t = i} => π.Message t)

theorem assign_eq_zero_iff (x : ∀ i, X i) (s : Fin L → F) (r : π.Coins) :
    (∀ i, (π.assign server input).encode i (x i) (s, r) = 0) ↔ ∀ t, π.encode t (input t (x (server t))) (s, r) = 0 :=
  ⟨fun h t => congrFun (h (server t)) ⟨t, rfl⟩, fun h i => funext fun ⟨t, ht⟩ => by subst ht; exact h t⟩

variable {π server input} in
theorem IsFor.assign_of {f : (∀ i, X i) → Bool}
    (reveals : ∀ x, f x = true → ∀ s r, (∀ t, π.encode t (input t (x (server t))) (s, r) = 0) → s = 0)
    (hides : ∀ x, f x = false → ∀ s, ∃ r, ∀ t, π.encode t (input t (x (server t))) (s, r) = 0) :
    (π.assign server input).IsFor f where
  reveals x hx s r zero := reveals x hx s r ((π.assign_eq_zero_iff server input x s r).1 zero)
  hides x hx s := (hides x hx s).imp fun r => (π.assign_eq_zero_iff server input x s r).2

end LinearProtocol
end LongSecrets
