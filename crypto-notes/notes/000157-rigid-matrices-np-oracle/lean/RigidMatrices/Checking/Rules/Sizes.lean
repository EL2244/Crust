import RigidMatrices.Checking.Rules.Tuples

/-! # Sizes: polylogarithmic, polynomial, and with a given exponent -/

noncomputable section

namespace RigidMatrices

variable {Γ Δ : Type} [Context Γ] [Context Δ] {m : Slack} {T T' a b e n n' : Γ → ℕ} {k : ℕ}

namespace Logarithmic

theorem of_le (h : Logarithmic b) (n : Γ → ℕ) (le : ∀ γ, n γ ≤ b γ) : Logarithmic n :=
  h.imp fun _ h γ => (le γ).trans (h γ)

theorem comp (h : Logarithmic n) (g : Δ → Γ) (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    Logarithmic fun x => n (g x) := h.imp fun _ le x => order x ▸ le (g x)

theorem const : Logarithmic fun _ : Γ => k := ⟨k, fun _ => Nat.le_mul_of_pos_right k (by omega)⟩

theorem of_arithmetic (le : ∀ γ, n γ ≤ 1000 * (logOrder γ + 1)) : Logarithmic n := ⟨_, le⟩

@[checkable] theorem add : Logarithmic a → Logarithmic b → Logarithmic fun γ => a γ + b γ :=
  fun ⟨c, le⟩ ⟨d, le'⟩ => ⟨c + d, fun γ => by rw [Nat.add_mul]; exact Nat.add_le_add (le γ) (le' γ)⟩

@[checkable] theorem const_mul : Logarithmic a → Logarithmic fun γ => k * a γ :=
  fun ⟨c, le⟩ => ⟨k * c, fun γ => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k (le γ)⟩

end Logarithmic

namespace AtMost

theorem of_le (h : AtMost m T b) (n : Γ → ℕ) (le : ∀ γ, n γ ≤ b γ) : AtMost m T n :=
  h.imp fun _ h γ => (le γ).trans (h γ)

theorem of_arithmetic (le : ∀ γ, n γ ≤ T γ) : AtMost m T n := ⟨0, fun γ => by have := le γ; simp; omega⟩

protected theorem refl : AtMost m T T := of_arithmetic fun _ => le_rfl

theorem mono (h : AtMost m T' n) (le : AtMost m T T') : AtMost m T n := h.elim fun c h => (le.absorb c).of_le n h

theorem of_polylog (h : AtMost .polylog T n) : AtMost m T n :=
  h.imp fun c h γ => (h γ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (m.le_base _) c))

theorem const : AtMost m T fun _ => k :=
  ⟨k, fun γ => (Nat.lt_pow_self (by have := m.le_base (logOrder γ); omega)).le.trans
    (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem free (h : AtMost m (fun _ => 0) n) : AtMost m T n := h.mono const

@[checkable] theorem mul_right : AtMost m T a → AtMost m (fun _ => 0) b → AtMost m T fun γ => a γ * b γ :=
  fun ⟨c, le⟩ ⟨d, le'⟩ => ⟨c + d, fun γ => by
    simpa only [Nat.pow_add, Nat.mul_assoc, Nat.zero_add, Nat.one_mul] using Nat.mul_le_mul (le γ) (le' γ)⟩

@[checkable] theorem mul_left (ha : AtMost m (fun _ => 0) a) (hb : AtMost m T b) : AtMost m T fun γ => a γ * b γ :=
  (hb.mul_right ha).of_le _ fun _ => (Nat.mul_comm _ _).le

@[checkable] theorem add : AtMost m T a → AtMost m T b → AtMost m T fun γ => a γ + b γ := by
  rintro ⟨c, le⟩ ⟨d, le'⟩
  refine ((AtMost.refl.absorb (c + d)).mul_right (const (k := 2))).of_le _ fun γ => ?_
  have := (le γ).trans (m.mul_pow_le _ _ (Nat.le_add_right c d))
  have := (le' γ).trans (m.mul_pow_le _ _ (Nat.le_add_left d c))
  omega

@[checkable] theorem pow (h : AtMost m (fun _ => 0) a) : AtMost m T fun γ => a γ ^ k := by
  induction k with
  | zero => exact const (k := 1)
  | succ k ih => exact ih.mul_right h

theorem of_logarithmic : Logarithmic n → AtMost m T n := fun ⟨c, le⟩ =>
  ((const (k := c)).mul_right (b := fun γ : Γ => logOrder γ + 1) ⟨1, fun γ => by
    have := m.le_base (logOrder γ); simp; omega⟩).of_le n le

/-- A constant to a logarithmic power is polynomial. -/
@[checkable] theorem const_pow (h : Logarithmic a) : AtMost .poly T fun γ => k ^ a γ := by
  obtain ⟨c, le⟩ := h.const_mul (k := k)
  refine free ⟨c, fun γ => ?_⟩
  calc k ^ a γ ≤ (2 ^ k) ^ a γ := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2 ^ (c * (logOrder γ + 1)) := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right Nat.two_pos (le γ)
    _ = _ := by rw [Nat.mul_comm c, Nat.pow_mul, Nat.pow_succ']; simp [Slack.base]

theorem of_exponent (h : HasExponent a n) (le : ∀ γ, a γ ≤ e γ) : AtMost .polylog (fun γ => 2 ^ e γ) n :=
  mono h (of_arithmetic fun γ => Nat.pow_le_pow_right Nat.two_pos (le γ))

/-- A loop of negligible length costs no more than its body. -/
theorem loop (h : AtMost m (fun _ => 0) n) : AtMost m T fun γ => n γ * (T γ + 1) := h.mul_left (AtMost.refl.add const)

end AtMost

theorem Logarithmic.atMost (h : Logarithmic n) : Polylog n := .of_logarithmic h

namespace HasExponent

theorem atMost (h : HasExponent a n) : AtMost .polylog (fun γ => 2 ^ a γ) n := h

theorem mono (h : HasExponent a n) (le : ∀ γ, a γ ≤ e γ) : HasExponent e n := AtMost.of_exponent h le

theorem of_le (h : HasExponent a b) (n : Γ → ℕ) (le : ∀ γ, n γ ≤ b γ) : HasExponent a n := h.atMost.of_le n le

theorem comp (h : HasExponent a n) (g : Δ → Γ) (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) :
    HasExponent (fun x => a (g x)) fun x => n (g x) := h.atMost.comp g order

theorem zero (h : Polylog n) : HasExponent (fun _ => 0) n := h.free

@[checkable] theorem two_pow : HasExponent a fun γ => 2 ^ a γ := AtMost.refl

@[checkable] theorem add (h : HasExponent a n) (h' : HasExponent b n') :
    HasExponent (fun γ => max (a γ) (b γ)) fun γ => n γ + n' γ :=
  AtMost.add (h.mono fun _ => le_max_left _ _) (h'.mono fun _ => le_max_right _ _)

theorem le_pow (h : HasExponent a n) : ∃ c, ∀ γ, n γ ≤ 2 ^ a γ * (logOrder γ + 2) ^ c := by
  obtain ⟨c, le⟩ := h
  refine ⟨c + 1, fun γ => (le γ).trans ?_⟩
  rw [Nat.pow_succ', ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have := Nat.two_pow_pos (a γ)
  rw [Nat.mul_add]
  beta_reduce
  omega

@[checkable] theorem mul (h : HasExponent a n) (h' : HasExponent b n') :
    HasExponent (fun γ => a γ + b γ) fun γ => n γ * n' γ := by
  obtain ⟨⟨c, le⟩, d, le'⟩ := And.intro h.le_pow h'.le_pow
  refine ⟨c + d, fun γ => (Nat.mul_le_mul (le γ) (le' γ)).trans ?_⟩
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- A loop of length about `2 ^ a` leaves the exponent `e - a` for its body. -/
theorem loop (h : HasExponent a n) (le : ∀ γ, a γ ≤ e γ) :
    AtMost .polylog (fun γ => 2 ^ e γ) fun γ => n γ * (2 ^ (e γ - a γ) + 1) :=
  .of_exponent (h.mul (b := fun γ => e γ - a γ) (AtMost.refl.add .const)) fun γ => by have := le γ; omega

end HasExponent

attribute [checkable] Nat.sub_le Nat.div_le_self Nat.mod_le Nat.min_le_right Nat.min_le_left Nat.sqrt_le_self Fin.isLt
  Nat.log2_le_self

end RigidMatrices
