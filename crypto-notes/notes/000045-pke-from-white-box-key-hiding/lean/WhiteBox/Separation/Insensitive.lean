import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Basic
import WhiteBox.Separation.Queries

/-!
# Experiments that hardly notice a change of the oracle

Inverting `f` and telling two obfuscations apart are questions about a hidden random point. So they are out of reach of an
experiment whose outcome hardly changes when the oracle is changed at a random point.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography

variable {α β : Type}

/-- Answers to all queries, which need not form an obfuscation oracle. -/
abbrev Answers : Type := Query BitString → BitString

/-- Let the answers be changed at random, so that a query of size `s` is affected with probability at most `s p`. Then the
outcome of the experiment `m` moves by at most `K p` in statistical distance, on average. -/
def Insensitive (m : Answers → Law α) (K : ℕ) : Prop :=
  ∀ (Γ : Answers) (ν : Law Answers) (p : ℝ), 0 ≤ p → (∀ q, ν.pr (· q ≠ Γ q) ≤ q.size * p) →
    (ν.ex fun Γ' => statDist (m Γ) (m Γ')) ≤ K * p

/-- An algorithm of small cost rarely meets such a change. -/
theorem pr_asks_changed_le {Q R : Type} {A : QueryAlg Q R α} {size : Q → ℕ} {w : ℕ} {Γ : Q → R} {ν : Law (Q → R)} {p : ℝ}
    (cheap : A.CostsAtMost size w) (nonneg : 0 ≤ p) (rare : ∀ q, ν.pr (· q ≠ Γ q) ≤ size q * p) :
    (ν.pr fun Γ' => ∃ q ∈ A.asked Γ, Γ' q ≠ Γ q) ≤ w * p := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cheap.sum_le Γ)) nonneg)
  induction A.asked Γ with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact (ν.pr_le_add fun Γ' h => by simpa using h).trans (add_le_add (rare q) ih)

namespace Insensitive
variable {m : Answers → Law α} {K K' : ℕ}

theorem const (μ : Law α) : Insensitive (fun _ => μ) K := fun _ _ _ nonneg _ => by
  simp only [statDist_self, Law.ex_const]
  positivity

theorem mono (h : Insensitive m K) (le : K ≤ K') : Insensitive m K' := fun Γ ν p nonneg rare =>
  (h Γ ν p nonneg rare).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) nonneg)

theorem query (q : Query BitString) : Insensitive (fun Γ => .pure (Γ q)) q.size := fun Γ ν _ _ rare =>
  (ν.ex_mono fun Γ' => (close_map_map (.pure Γ') (· q) fun _ => Γ q).symm.statDist_le).trans (rare q)

protected theorem bind {m' : α → Answers → Law β} (h : Insensitive m K) (h' : ∀ a, Insensitive (m' a) K') :
    Insensitive (fun Γ => (m Γ).bind (m' · Γ)) (K + K') := fun Γ ν p nonneg rare => by
  refine (ν.ex_mono fun Γ' => (statDist_triangle _ ((m Γ).bind (m' · Γ')) _).trans
    (add_le_add (statDist_bind_le_ex ..) (statDist_bind_le ..))).trans ?_
  rw [Law.ex_add, Law.ex_comm, Nat.cast_add, add_mul, add_comm]
  exact add_le_add (h Γ ν p nonneg rare) (Law.ex_le_const _ fun a => h' a Γ ν p nonneg rare)

protected theorem map (h : Insensitive m K) (f : α → β) : Insensitive (fun Γ => (m Γ).map f) K :=
  h.bind (K' := 0) fun a => const (.pure (f a))

end Insensitive
end WhiteBox.Separation
