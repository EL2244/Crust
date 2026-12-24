import AnyHardCode.Calculus.Linear
import AnyHardCode.Calculus.Sizes.Small

/-! # The size of the linear rule

A linear map costs as much as its terms, however they are spread over its outputs. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α β F : Type} [Field F] [Fintype F] [Coded F] {Λ j k K : α → ℕ} {A B : α → Line F} {ι κ τ : α → Type}
  [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] [∀ a, Fintype (τ a)] [∀ a, Coded (τ a)]

theorem Line.Small.slack {Λ' : α → ℕ} (h : Line.Small Λ A k) (le : ∀ a, Λ a ≤ Λ' a + k a) : Line.Small Λ' A k :=
  ⟨h.soft.weaken 1 (fun a => by have := le a; omega) fun _ => le_rfl⟩

omit [∀ a, Coded (κ a)] [∀ a, Coded (τ a)] in
/-- Terms with weights `2^w` are sorted by their targets. Then the budget can be divided among the targets. -/
theorem exists_divides [∀ a, DecidableEq (κ a)] (target : ∀ a, τ a → κ a) {w : (Σ a, κ a) → ℕ} (le : ∀ p, w p ≤ K p.1)
    (total : Soft Λ (fun a => ∑ t, 2 ^ w ⟨a, target a t⟩ + ∑ i, 2 ^ w ⟨a, i⟩) K) :
    ∃ j, Count (fun p : Σ a, κ a => Λ p.1 + K p.1) (fun p => {t // target p.1 t = p.2}) j ∧
      Divides (fun a => Λ a + K a) (fun p => j p + w p) K := by
  let m (p : Σ a, κ a) := Fintype.card {t // target p.1 t = p.2}
  have sorted (a : α) : ∑ i, m ⟨a, i⟩ * 2 ^ w ⟨a, i⟩ = ∑ t, 2 ^ w ⟨a, target a t⟩ := by
    rw [← Fintype.sum_fiberwise' (target a) fun i => 2 ^ w ⟨a, i⟩]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_const _).symm
  refine ⟨fun p => min (Nat.log 2 (m p) + 1) (K p.1 - w p), ⟨fun _ => inferInstance, ⟨total.le.imp fun c h p => ?_⟩⟩,
    fun p => by have := le p; dsimp only; omega,
    (((Soft.const 2).mul' total).weaken 0 (fun _ => by omega) fun a => le_refl (K a)).of_le fun a => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    rcases le_total (Nat.log 2 (m p) + 1) (K p.1 - w p) with few | many
    · rw [min_eq_left few]
      exact (Nat.lt_pow_succ_log_self one_lt_two (m p)).le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    · refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (w p))
      rw [min_eq_right many, mul_assoc, ← pow_add, Nat.sub_add_cancel (le p)]
      calc m p * 2 ^ w p ≤ ∑ i, m ⟨p.1, i⟩ * 2 ^ w ⟨p.1, i⟩ :=
          Finset.single_le_sum_of_canonicallyOrdered (f := fun i => m ⟨p.1, i⟩ * 2 ^ w ⟨p.1, i⟩) (Finset.mem_univ p.2)
        _ ≤ (Λ p.1 + K p.1 + 2) ^ c * 2 ^ K p.1 := (sorted p.1).trans_le (le_of_add_le_left (h p.1))
        _ ≤ _ := by gcongr ?_ ^ _ * _; omega
  · rw [← sorted, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (min_le_left ..) _)).trans ?_
    have := Nat.mul_le_mul_left (2 ^ w ⟨a, i⟩) (Nat.pow_log_le_add_one 2 (m ⟨a, i⟩))
    rw [pow_add, pow_succ]
    linarith

namespace Derivation.Small

theorem slack {Λ' : α → ℕ} {d : ∀ a, A a ⊢ B a} (h : Small Λ d k) (le : ∀ a, Λ a ≤ Λ' a + k a) : Small Λ' d k :=
  ⟨h.source.slack le, h.length.weaken 1 (fun a => by have := le a; omega) fun _ => le_rfl,
    h.size.imp fun _ h => ⟨h.1.weaken 1 (fun a => by have := le a; omega) fun _ => le_rfl, h.2⟩⟩

@[size] theorem add {C : α → Line F} {source : ∀ a, (Round.add (C a)).premise = A a}
    {target : ∀ a, (Round.add (C a)).conclusion = B a} (h : Line.Small Λ C k) :
    Small Λ (fun a => Derivation.ofRound (.add (C a)) (source a) (target a)) k :=
  have twice : Line.Small Λ (fun a => ⋁ _ : Bool, C a) k := by size
  ofRound ((((h.soft.add h.soft).add (.const' 1)).of_le fun _ => width_prod ..).add h.soft) (twice.congr source)
    (h.congr target)

/-- A contraction takes logarithmically many rounds. -/
@[size] theorem contract (count : Count Λ ι j) (h : Line.Small Λ A k) :
    Small Λ (fun a => contract (ι a) (A a)) fun a => j a + k a :=
  trans (by size) <| trans (iterate' ((count.card.mono fun _ => Nat.le_add_right ..).log.add (.const 1))
    (by size) (by size) (by size)) (by size)

variable [∀ a, DecidableEq (κ a)] {Ξ : ∀ a, Gate F (ι a)} {Ξ' : ∀ a, Gate F (κ a)} {A : ∀ a, ι a → Line F}
  {B : ∀ a, κ a → Line F} {source : ∀ a, τ a → ι a} {target : ∀ a, τ a → κ a} {coef : ∀ a, τ a → F}
  {d : ∀ a t, A a (source a t) ⊢ B a (target a t)}
  {maps : ∀ a s c, (Ξ a).Shares s c →
    (Ξ' a).Shares s fun i => ∑ t, if target a t = i then coef a t * c (source a t) else 0}

/-- Each output may have a size of its own for its terms. -/
theorem linear' (w : (Σ a, κ a) → ℕ) (le : ∀ p, w p ≤ K p.1)
    (total : Soft Λ (fun a => ∑ t, 2 ^ w ⟨a, target a t⟩ + ∑ i, 2 ^ w ⟨a, i⟩) K)
    (premise : Line.Small Λ (fun a => gate (Ξ a) (A a)) K)
    (hB : Line.Small (fun p : Σ a, κ a => Λ p.1) (fun p => B p.1 p.2) w)
    (hd : Small (fun p : Σ a, τ a => Λ p.1) (fun p => d p.1 p.2) fun p => w ⟨p.1, target p.1 p.2⟩) :
    Small Λ (fun a => linear (Ξ a) (Ξ' a) (source a) (target a) (coef a) (d a) (maps a)) K := by
  obtain ⟨j, count, divides⟩ := exists_divides target le total
  have terms := (hd.slack (Λ' := fun p => Λ p.1 + K p.1) fun _ => by omega).pull
    (fun p : Σ p : Σ a, κ a, {t // target p.1 t = p.2} => ⟨p.1.1, p.2.1⟩) (fun p => w p.1) fun p => by simp only [p.2.2, le_rfl]
  have outputs := hB.slack (Λ' := fun p => Λ p.1 + K p.1) fun _ => by omega
  exact slack (Λ := fun a => Λ a + K a)
    (trans (convert (premise.slack fun _ => by omega) (.gate' divides (.gate count terms.source)))
      (inGate' divides (trans (inGate count (cast terms)) (contract count outputs)))) fun _ => le_rfl

@[size] theorem linear (terms : Count Λ τ j) (outputs : Count Λ κ j)
    (premise : Line.Small Λ (fun a => gate (Ξ a) (A a)) K)
    (hB : Line.Small (fun p : Σ a, κ a => Λ p.1) (fun p => B p.1 p.2) fun p => k p.1)
    (hd : Small (fun p : Σ a, τ a => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => AnyHardCode.linear (Ξ a) (Ξ' a) (source a) (target a) (coef a) (d a) (maps a))
      fun a => max (K a) (j a + k a) :=
  linear' (fun p => k p.1) (fun _ => by omega)
    (((terms.card.add outputs.card).mul' (.two_pow (k := k))).of_le (by simp [add_mul])) (by size) hB hd

@[size] theorem annotate [∀ a, DecidableEq (ι a)] {Ξ' : ∀ a, Gate F (ι a ⊕ κ a)}
    {extend : ∀ a s c, (Ξ a).Shares s c → ∃ c', (Ξ' a).Shares s (Sum.elim c c')} (old : Count Λ ι j) (new : Count Λ κ j)
    (hA : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => AnyHardCode.annotate (Ξ a) (Ξ' a) (A a) (extend a)) fun a => j a + k a := by
  have one : Count (fun p : Σ a, ι a ⊕ κ a => Λ p.1) (fun p => {i // Sum.inl i = p.2}) fun _ => 0 :=
    .of_card_le fun _ =>
      Fintype.card_le_one_iff.2 fun i i' => Subtype.ext (Sum.inl_injective (i.2.trans i'.2.symm))
  size

end Derivation.Small

end AnyHardCode
