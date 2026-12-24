import RigidMatrices.AlmostLinear.Small
import RigidMatrices.Checking

/-!
# Matrices with entries of polylog(N) bits

A fixed formula in such matrices has such entries again, even with polylogarithmic powers and polynomially long sums.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {Γ : Type} [Context Γ] {n : Γ → ℕ} {X Y : ∀ γ : Γ, IntMatrix (logOrder γ)}

/-- The entries have polylog(N) bits. -/
def Moderate (X : ∀ γ : Γ, IntMatrix (logOrder γ)) : Prop := ∃ c, ∀ γ, Small ((logOrder γ + 2) ^ c) (X γ)

namespace Moderate

theorem of_small (b : Γ → ℕ) (small : ∀ γ, Small (b γ) (X γ)) (short : Polylog b := by checkable) : Moderate X :=
  Exists.imp (fun _ le γ => (small γ).mono ((le γ).trans_eq (Nat.one_mul _))) short

theorem of_bits (bits : ∀ γ u v, ∃ b : Bool, X γ u v = b.toNat := by exact fun _ _ _ => ⟨_, rfl⟩) : Moderate X :=
  of_small (fun _ => 0) fun γ u v => by obtain ⟨_ | _, bit⟩ := bits γ u v <;> simp [bit]

theorem weaken {D : Γ → Type} [∀ γ, Data (D γ)] (h : Moderate X) : Moderate fun x : Σ γ, D γ => X x.1 :=
  Exists.imp (fun _ h x => h x.1) h

/-- Entries may be moved, negated or set to zero. -/
theorem of_le (h : Moderate X) (le : ∀ γ u v, ∃ u' v', |Y γ u v| ≤ |X γ u' v'|) : Moderate Y :=
  Exists.imp (fun _ h γ u v => let ⟨_, _, le⟩ := le γ u v; le.trans (h γ ..)) h

theorem add : Moderate X → Moderate Y → Moderate fun γ => X γ + Y γ
  | ⟨c, h⟩, ⟨c', h'⟩ => of_small (fun γ => (logOrder γ + 2) ^ c + (logOrder γ + 2) ^ c' + 1) fun γ =>
    ((h γ).mono (Nat.le_add_right ..)).add ((h' γ).mono (Nat.le_add_left ..))

theorem sub (h : Moderate X) (h' : Moderate Y) : Moderate fun γ => X γ - Y γ := by
  simpa only [sub_eq_add_neg] using h.add (h'.of_le (Y := fun γ => -Y γ) fun _ u v => ⟨u, v, (abs_neg _).le⟩)

theorem mul : Moderate X → Moderate Y → Moderate fun γ => X γ * Y γ
  | ⟨c, h⟩, ⟨c', h'⟩ =>
    of_small (fun γ => logOrder γ + ((logOrder γ + 2) ^ c + (logOrder γ + 2) ^ c')) fun γ => (h γ).mul (h' γ)

theorem hadamard : Moderate X → Moderate Y → Moderate fun γ => X γ ⊙ Y γ
  | ⟨c, h⟩, ⟨c', h'⟩ => of_small (fun γ => (logOrder γ + 2) ^ c + (logOrder γ + 2) ^ c') fun γ => (h γ).hadamard (h' γ)

/-- An entrywise power. -/
theorem power (h : Moderate X) (few : Polylog n) : Moderate fun γ => (X γ).map (· ^ n γ) := by
  obtain ⟨c, h⟩ := h
  refine of_small (fun γ => (logOrder γ + 2) ^ c * n γ) fun γ u v => ?_
  rw [map_apply, abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h γ u v) _

/-- A multiple by a power of two. -/
theorem shift (h : Moderate X) (few : Polylog n) : Moderate fun γ => (2 ^ n γ : ℤ) • X γ :=
  (of_small (X := fun γ => .of fun _ _ => 2 ^ n γ) n (fun _ _ _ => by simp) few).hadamard h

/-- All partial sums of a polynomially long sum have one bound. -/
theorem partial_sums {X : ∀ γ, Fin (n γ) → IntMatrix (logOrder γ)} (h : Moderate fun x : Σ γ, Fin (n γ) => X x.1 x.2)
    (short : PolySize n) : ∃ c, ∀ γ (I : Finset (Fin (n γ))), Small ((logOrder γ + 2) ^ c) (∑ i ∈ I, X γ i) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', le⟩ := short
  obtain ⟨k, bound⟩ : Polylog fun γ : Γ => (logOrder γ + 1) * c' + (logOrder γ + 2) ^ c := by checkable
  refine ⟨k, fun γ I => Small.mono (fun u v => ?_) ((bound γ).trans_eq (Nat.one_mul _))⟩
  have count : #I ≤ 2 ^ ((logOrder γ + 1) * c') :=
    (card_le_univ I).trans (by simpa [Slack.base, pow_mul, pow_succ'] using le γ)
  rw [Matrix.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans <|
    (sum_le_sum (g := fun _ => 2 ^ (logOrder γ + 2) ^ c) fun i _ => h ⟨γ, i⟩ u v).trans ?_
  rw [sum_const, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

theorem sum {X : ∀ γ, Fin (n γ) → IntMatrix (logOrder γ)} (h : Moderate fun x : Σ γ, Fin (n γ) => X x.1 x.2)
    (short : PolySize n := by checkable) : Moderate fun γ => ∑ i, X γ i :=
  (h.partial_sums short).imp fun _ h γ => h γ univ

end Moderate

end RigidMatrices.AlmostLinear
