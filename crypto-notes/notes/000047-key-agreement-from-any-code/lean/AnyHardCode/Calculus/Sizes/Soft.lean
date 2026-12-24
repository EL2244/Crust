import AnyHardCode.Basic.Tuple
import AnyHardCode.Tactic.Size

/-! # Bounds up to logarithmic factors

All bounds are powers of two, so that comparing them is linear arithmetic on their exponents. The parameter `Λ` is of the
order of `log n`. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α β : Type} {Λ f g j k K : α → ℕ}

/-- `f = Õ(2^k)`, where the `Õ` hides a polynomial in `Λ` and `k`. -/
structure Soft (Λ f k : α → ℕ) : Prop where
  le : ∃ c, ∀ a, f a ≤ (Λ a + k a + 2) ^ c * 2 ^ k a

namespace Soft

theorem use (h : Soft Λ f k) (φ : β → α) : Soft (fun b => Λ (φ b)) (fun b => f (φ b)) fun b => k (φ b) :=
  ⟨h.le.imp fun _ h b => h (φ b)⟩

theorem of_le (h : Soft Λ f k) (le : ∀ a, g a ≤ f a) : Soft Λ g k := ⟨h.le.imp fun _ h a => (le a).trans (h a)⟩

/-- The hidden factor may grow polynomially. -/
theorem weaken {Λ' : α → ℕ} (h : Soft Λ f k) (C : ℕ) (slack : ∀ a, Λ a + k a + 2 ≤ 2 ^ C * (Λ' a + K a + 2))
    (le : ∀ a, k a ≤ K a) : Soft Λ' f K := by
  obtain ⟨c, h⟩ := h
  refine ⟨(C + 1) * c, fun a => ?_⟩
  grw [h a, slack a, pow_mul, pow_succ]
  gcongr <;> grind

theorem mono (h : Soft Λ f k) (le : ∀ a, k a ≤ K a := by intro; beta_reduce; omega) : Soft Λ f K :=
  h.weaken 0 (fun a => by have := le a; omega) le

theorem pull (h : Soft Λ f k) (φ : β → α) (K : β → ℕ) (le : ∀ b, k (φ b) ≤ K b) :
    Soft (fun b => Λ (φ b)) (fun b => f (φ b)) K := (h.use φ).mono le

theorem two_pow : Soft Λ (fun a => 2 ^ k a) k := ⟨0, by simp⟩

theorem const (m : ℕ) : Soft Λ (fun _ => m) fun _ => 0 :=
  ⟨m, fun a => by simpa using Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 (Λ a)) m)⟩

theorem const' (m : ℕ) : Soft Λ (fun _ => m) k := (const m).mono fun _ => Nat.zero_le _

theorem self : Soft Λ Λ fun _ => 0 := ⟨1, by simp⟩

@[size] theorem mul (hf : Soft Λ f j) (hg : Soft Λ g k) : Soft Λ (fun a => f a * g a) fun a => j a + k a := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨d, hg⟩ := hg
  refine ⟨c + d, fun a => (Nat.mul_le_mul (hf a) (hg a)).trans ?_⟩
  rw [mul_mul_mul_comm, pow_add _ c, pow_add 2]
  gcongr <;> omega

theorem mul' (hf : Soft Λ f j) (hg : Soft Λ g k) (le : ∀ a, j a + k a ≤ K a := by intro; beta_reduce; omega) :
    Soft Λ (fun a => f a * g a) K := (hf.mul hg).mono le

@[size] theorem add (hf : Soft Λ f k) (hg : Soft Λ g k) : Soft Λ (fun a => f a + g a) k := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨d, hg⟩ := hg
  refine ⟨c + d + 1, fun a => ?_⟩
  calc f a + g a ≤ (Λ a + k a + 2) ^ (c + d) * 2 ^ k a + (Λ a + k a + 2) ^ (c + d) * 2 ^ k a :=
        add_le_add ((hf a).trans (by gcongr <;> omega)) ((hg a).trans (by gcongr <;> omega))
    _ = (Λ a + k a + 2) ^ (c + d) * 2 * 2 ^ k a := by ring
    _ ≤ _ := by rw [pow_succ]; gcongr; omega

@[size] theorem div (hf : Soft Λ f k) : Soft Λ (fun a => f a / g a) k := hf.of_le fun _ => Nat.div_le_self ..

/-- The logarithm of such a number is one of the hidden factors. -/
theorem log (h : Soft Λ f k) : Soft (fun a => Λ a + k a) (fun a => Nat.log 2 (f a)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine ((self.add (const 2)).mul (const (c + 1))).of_le fun a => ?_
  have : f a ≤ (2 ^ (Λ a + k a + 2)) ^ c * 2 ^ k a := (h a).trans (by gcongr; exact Nat.lt_two_pow_self.le)
  grw [this, ← pow_mul, ← pow_add, Nat.log_pow one_lt_two, Nat.mul_succ]
  omega

/-- A bound that does not depend on some variables holds for all their values at once. -/
theorem exists_bound {φ : β → α} {f : β → ℕ} (h : Soft (fun b => Λ (φ b)) f fun b => k (φ b)) :
    ∃ g, Soft Λ g k ∧ ∀ b, f b ≤ g (φ b) :=
  h.le.elim fun c h => ⟨fun a => (Λ a + k a + 2) ^ c * 2 ^ k a, ⟨c, fun _ => le_rfl⟩, h⟩

/-- A bound that is polynomial in `2^Λ` hides only powers of `Λ`. -/
theorem exists_le (h : Soft Λ f k) (le : ∀ a, k a ≤ 15 * Λ a := by intro; beta_reduce; omega) :
    ∃ c, ∀ a, f a ≤ (Λ a + 2) ^ c * 2 ^ k a := by
  obtain ⟨c, h⟩ := h
  refine ⟨5 * c, fun a => ?_⟩
  grw [h a, pow_mul]
  gcongr ?_ ^ _ * _
  calc Λ a + k a + 2 ≤ 2 ^ 4 * (Λ a + 2) := by grind
    _ ≤ (Λ a + 2) ^ 4 * (Λ a + 2) := by gcongr; omega

end Soft

/-! ## The number of inputs of a gate -/

/-- The type `ι` has `Õ(2^k)` elements. -/
structure Count (Λ : α → ℕ) (ι : α → Type) (k : α → ℕ) : Prop where
  finite : ∀ a, Finite (ι a)
  soft : Soft Λ (fun a => Nat.card (ι a)) k

namespace Count
variable {ι κ : α → Type}

theorem pull (h : Count Λ ι k) (φ : β → α) (K : β → ℕ) (le : ∀ b, k (φ b) ≤ K b) :
    Count (fun b => Λ (φ b)) (fun b => ι (φ b)) K := ⟨fun _ => h.finite _, h.soft.pull φ K le⟩

theorem of_card_le [∀ a, Fintype (ι a)] (le : ∀ a, Fintype.card (ι a) ≤ 2 ^ k a) : Count Λ ι k :=
  ⟨fun _ => inferInstance, Soft.two_pow.of_le fun a => Nat.card_eq_fintype_card.trans_le (le a)⟩

theorem const (ι : Type) [Finite ι] : Count Λ (fun _ => ι) fun _ => 0 := ⟨fun _ => inferInstance, .const _⟩

@[size] theorem card [∀ a, Fintype (ι a)] (h : Count Λ ι k) : Soft Λ (fun a => Fintype.card (ι a)) k :=
  h.soft.of_le fun _ => Nat.card_eq_fintype_card.ge

@[size] theorem fin (h : Soft Λ f k) : Count Λ (fun a => Fin (f a)) k := ⟨fun _ => inferInstance, h.of_le (by simp)⟩

@[size] theorem prod (h : Count Λ ι j) (h' : Count Λ κ k) : Count Λ (fun a => ι a × κ a) fun a => j a + k a :=
  have := h.finite; have := h'.finite
  ⟨fun _ => inferInstance, (h.soft.mul h'.soft).of_le fun _ => (Nat.card_prod ..).le⟩

@[size] theorem sum (h : Count Λ ι k) (h' : Count Λ κ k) : Count Λ (fun a => ι a ⊕ κ a) k :=
  have := h.finite; have := h'.finite
  ⟨fun _ => inferInstance, (h.soft.add h'.soft).of_le fun _ => Nat.card_sum.le⟩

@[size] theorem option (h : Count Λ ι k) : Count Λ (fun a => Option (ι a)) k :=
  have := h.finite
  ⟨fun _ => inferInstance, (h.soft.add (.const' 1)).of_le fun _ => Finite.card_option.le⟩

@[size] theorem sigma {κ : ∀ a, ι a → Type} (h : Count Λ ι j)
    (h' : Count (fun p : Σ a, ι a => Λ p.1) (fun p => κ p.1 p.2) fun p => k p.1) :
    Count Λ (fun a => Σ i, κ a i) fun a => j a + k a := by
  have := fun a => @Fintype.ofFinite _ (h.finite a)
  have : ∀ a i, Fintype (κ a i) := fun a i => @Fintype.ofFinite _ (h'.finite ⟨a, i⟩)
  obtain ⟨b, hb, le⟩ := h'.soft.exists_bound
  refine ⟨fun _ => inferInstance, (h.card.mul hb).of_le fun a => ?_⟩
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => Fintype.card (κ a i)) (b a) fun i _ => by simpa using le ⟨a, i⟩

@[size] theorem subtype {p : ∀ a, ι a → Prop} (h : Count Λ ι k) : Count Λ (fun a => Subtype (p a)) k :=
  have := h.finite
  ⟨fun _ => inferInstance, h.soft.of_le fun _ => Finite.card_subtype_le _⟩

variable {s t : ∀ a, Finset (ι a)}

@[size] theorem members (h : Soft Λ (fun a => (s a).card) k) : Count Λ (fun a => {i // i ∈ s a}) k :=
  ⟨fun _ => inferInstance, h.of_le (by simp)⟩

@[size] theorem finset (h : Count Λ ι k) : Soft Λ (fun a => (s a).card) k :=
  have := fun a => @Fintype.ofFinite _ (h.finite a)
  h.card.of_le fun _ => Finset.card_le_univ _

@[size] theorem union [∀ a, DecidableEq (ι a)] (h : Soft Λ (fun a => (s a).card) k)
    (h' : Soft Λ (fun a => (t a).card) k) : Soft Λ (fun a => (s a ∪ t a).card) k :=
  (h.add h').of_le fun _ => Finset.card_union_le ..

@[size] theorem singleton {i : ∀ a, ι a} : Soft Λ (fun a => ({i a} : Finset (ι a)).card) fun _ => 0 := .const 1

end Count

end AnyHardCode
