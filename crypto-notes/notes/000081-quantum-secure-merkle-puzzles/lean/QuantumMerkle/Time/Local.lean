import QuantumMerkle.Time.Sizes
import QuantumMerkle.Time.Access

/-! # Costs and functions that depend on the size of the protocol -/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM

/-- Each number in `f p x` is computed in polylogarithmic time, by looking at a few numbers in `x`. -/
structure Local {α β : Size → Type} [∀ p, Probe (α p)] [∀ p, Probe (β p)] (f : ∀ p, α p → β p) : Prop where
  run : ∀ {Γ : Type} [Stored Γ] {p : Γ → Size} {x : ∀ a, α (p a)},
    Known p → Accessible x → Accessible fun a => f (p a) (x a)

theorem Local.map {α β : Size → Type} [∀ p, Probe (α p)] [∀ p, Probe (β p)] {f : ∀ p, α p → β p} (h : Local f) {Γ : Type}
    [Stored Γ] {p : Γ → Size} {n : Γ → ℕ} {x : ∀ a, Fin (n a) → α (p a)} (hp : Known p) (hn : Quick n) (hx : Accessible x) :
    Accessible fun a i => f (p a) (x a i) := .lam hn (h.run hp.weaken hx.entry)

/-- `n` is at most `T`, up to logarithmic factors. -/
def About (n T : Size → ℕ) : Prop := ∃ s, Few s ∧ ∀ p, n p ≤ T p * s p

theorem Size.le_total (p : Size) : 2 ^ p.ℓ ≤ p.total := Nat.le_mul_of_pos_left _ p.pos

theorem Size.total_pos (p : Size) : 0 < p.total := p.ℓ.two_pow_pos.trans_le p.le_total

namespace About
variable {m n T : Size → ℕ}

theorem of_le (le : ∀ p, n p ≤ T p) : About n T := ⟨_, .const 1, by simpa using le⟩

theorem refl : About n n := of_le fun _ => le_rfl

theorem of_few (h : Few n) (pos : ∀ p, 0 < T p) : About n T := ⟨n, h, fun p => Nat.le_mul_of_pos_left _ (pos p)⟩

theorem trans : About m n → About n T → About m T
  | ⟨_, hs, le⟩, ⟨_, hs', le'⟩ =>
    ⟨_, hs'.mul hs, fun p => (le p).trans ((Nat.mul_le_mul_right _ (le' p)).trans_eq (mul_assoc ..))⟩

theorem mono (h : About n T) (le : ∀ p, m p ≤ n p) : About m T := (of_le le).trans h

theorem add : About m T → About n T → About (fun p => m p + n p) T
  | ⟨_, hs, le⟩, ⟨_, hs', le'⟩ => ⟨_, hs.add hs', fun p => (Nat.add_le_add (le p) (le' p)).trans_eq (mul_add ..).symm⟩

theorem mul_few (h : About n T) (hm : Few m) : About (fun p => n p * m p) T := trans ⟨m, hm, fun _ => le_rfl⟩ h

theorem mul_left (m : Size → ℕ) : About n T → About (fun p => m p * n p) fun p => m p * T p
  | ⟨s, hs, le⟩ => ⟨s, hs, fun p => (Nat.mul_le_mul_left _ (le p)).trans_eq (mul_assoc ..).symm⟩

theorem within {Γ : Type} [Stored Γ] {p : Γ → Size} (hp : Known p) : About n T → Within (fun a => T (p a)) fun a => n (p a)
  | ⟨_, hs, le⟩ => ((hs.comp hp.quick).within_mul .self).mono fun _ => le _

theorem exists_exponent (h : About n Size.total) : ∃ c, ∀ p : Size, n p ≤ p.total * p.total.log2 ^ c := by
  obtain ⟨s, hs, le⟩ := h
  obtain ⟨c, bound⟩ := hs.polylog 1
  refine ⟨2 * c, fun p => (le p).trans (Nat.mul_le_mul_left _ ?_)⟩
  have large := p.large
  have four : 2 ^ 2 ≤ p.total := (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans p.le_total
  have log : 2 ≤ p.total.log2 := (Nat.le_log2 p.total_pos.ne').2 four
  have fits : Fits p.total p :=
    ⟨p.le_total, Nat.le_mul_of_pos_right _ p.ℓ.two_pow_pos, (modulus_spec (by omega)).1.le.trans p.le_total⟩
  refine (bound p p.total ⟨by omega, by rwa [pow_one], Nat.zero_le _⟩).trans ?_
  rw [budget, Nat.zero_add, one_mul, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith only [log]) c

end About
end QuantumMerkle.Time
