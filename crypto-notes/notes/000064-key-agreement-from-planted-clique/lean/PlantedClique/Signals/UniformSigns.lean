import PlantedClique.Signals.Scrambling
import Shared.Probability.RandomSubsets

/-!
# The signs of a signal are those of Definition 7.2

The paper gives each point one sign for each edge at its node, and asks that these be uniform subject to having
product 1. We make them from fair coins instead, one for each point and each pair of legs. This file checks that the law
is the same. No proof depends on it.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {U E D : Type} [Fintype E] [Fintype D] [DecidableEq U] {m : ℕ} (node : E → D → U)

/-- The signs `t`, one for each leg and each point, have the product 1 around each index. -/
def Cancels (t : E × D → Fin m → Bool) : Prop := ∀ u i, ∏ l : E × D with node l.1 l.2 = u, sgn (t l i) = 1

/-- The signs that the coins `σ` give, as bits. -/
def legBits (σ : (E × D) × (E × D) → Fin m → Bool) (l : E × D) (i : Fin m) : Bool := legSign node σ l i = 1

theorem sgn_legBits (σ : (E × D) × (E × D) → Fin m → Bool) (l : E × D) (i : Fin m) :
    sgn (legBits node σ l i) = legSign node σ l i := by
  rcases (abs_eq zero_le_one).1 (abs_legSign node σ l i) with sign | sign <;> norm_num [legBits, sign]

private theorem legBits_eq_iff {σ : (E × D) × (E × D) → Fin m → Bool} {t : E × D → Fin m → Bool} :
    legBits node σ = t ↔ ∀ l i, legSign node σ l i = sgn (t l i) := by
  have same (a b : Bool) : sgn a = sgn b ↔ a = b := by cases a <;> cases b <;> norm_num
  simp only [← sgn_legBits, same, funext_iff]

/-- These signs cancel, since each coin occurs twice in the product around an index. -/
private theorem cancels_legBits (σ : (E × D) × (E × D) → Fin m → Bool) : Cancels node (legBits node σ) := fun u i => by
  rw [prod_congr rfl fun l mem => by rw [sgn_legBits, legSign, (mem_filter.1 mem).2]]
  simp only [prod_mul_distrib]
  rw [prod_comm]
  simp only [← prod_mul_distrib, sgn_mul_self, prod_const_one]

/-- All signs that cancel occur. Choose a hub among the legs of each index, and give each leg its sign through the coin
that it shares with the hub. -/
private theorem exists_legSign_eq {t : E × D → Fin m → Bool} (h : Cancels node t) :
    ∃ σ, ∀ l i, legSign node σ l i = sgn (t l i) := by
  classical
  obtain empty | nonempty := isEmpty_or_nonempty (E × D)
  · exact ⟨fun _ _ => true, empty.elim⟩
  let hub : U → E × D := Function.invFun fun l => node l.1 l.2
  have atIndex (l : E × D) : node (hub (node l.1 l.2)).1 (hub (node l.1 l.2)).2 = node l.1 l.2 :=
    Function.invFun_eq (f := fun l : E × D => node l.1 l.2) ⟨l, rfl⟩
  refine ⟨fun p i => if p.2 = hub (node p.2.1 p.2.2) then t p.1 i else true, fun l i => ?_⟩
  have own : ∏ l' : E × D with node l'.1 l'.2 = node l.1 l.2, sgn (if l' = hub (node l'.1 l'.2) then t l i else true)
      = sgn (t l i) := by
    rw [prod_congr rfl fun l' mem => by rw [(mem_filter.1 mem).2]]
    simp only [apply_ite sgn, sgn_true, prod_ite_eq', mem_filter, mem_univ, atIndex, and_self, ite_true]
  -- The hub also receives the product of all these signs, which is 1.
  simp only [legSign, prod_mul_distrib, own]
  split_ifs
  · rw [h, mul_one]
  · simp

/-- They are all equally likely, because multiplying two sets of coins multiplies their signs. -/
private theorem pr_legBits_eq {t : E × D → Fin m → Bool} (h : Cancels node t) :
    ((unif _).pr fun σ => legBits node σ = t) = (unif _).pr fun σ => ∀ l (i : Fin m), legSign node σ l i = 1 := by
  obtain ⟨τ, signs⟩ := exists_legSign_eq node h
  let times (σ : (E × D) × (E × D) → Fin m → Bool) (p i) := σ p i == τ p i
  have twice : Function.Involutive times := fun σ => funext₂ fun p i => by
    simp only [times]; cases σ p i <;> cases τ p i <;> rfl
  have product (σ l i) : legSign node (times σ) l i = legSign node σ l i * sgn (t l i) := by
    rw [← signs, legSign, legSign, legSign, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by simp only [times, sgn_beq]; ring
  rw [← pr_unif_comp (law_bijective twice.bijective)]
  simp only [legBits_eq_iff, product]
  exact Law.pr_congr _ fun σ => forall₂_congr fun l i => by cases t l i <;> simp

/-- **Definition 7.2.** The signs are uniform subject to cancelling. -/
theorem law_legBits : law (legBits node (m := m)) = (unif _).cond (Cancels node) := by
  classical
  have some : (univ.filter (Cancels node (m := m))).Nonempty := ⟨fun _ _ => true, by simp [Cancels]⟩
  rw [unif_cond _ some]
  refine Law.eq_unifOn_of_mass_eq some (fun t mem => ?_) fun t ht t' ht' => ?_
  · obtain ⟨σ, rfl⟩ := mem_support_law.1 mem
    exact mem_filter.2 ⟨mem_univ _, cancels_legBits node σ⟩
  · exact (pr_legBits_eq node (mem_filter.1 ht).2).trans (pr_legBits_eq node (mem_filter.1 ht').2).symm

end PlantedClique
