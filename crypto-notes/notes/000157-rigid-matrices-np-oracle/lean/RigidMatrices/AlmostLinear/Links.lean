import RigidMatrices.AlmostLinear.Norms

/-!
# The prover links the results

The prover lifts the results of a program from the last to the first, each time adding the carry of the lifting that it
has just made. The carries stay small, so the remainders are small as well.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

section

variable {ν a b n : ℕ}

theorem expansion_le (a : ℕ) (F : Lifting p ν) (u v) :
    (expansion p a fun i => (F i).value) u v ≤ p ^ a * 2 ^ (ν + 2 * p + 1) := by
  induction a with
  | zero => simp [expansion]
  | succ a ih =>
    rw [expansion, sum_range_succ, Nat.pow_succ p, Nat.mul_right_comm]
    exact (Nat.add_le_add ih (Nat.mul_le_mul_left (p ^ a) ((F a).value_lt u v).le)).trans
      (Nat.mul_two _ ▸ Nat.mul_le_mul_left _ (Nat.Prime.two_le Fact.out))

/-- The carry of a lifting is no larger than a described matrix, however many digits the lifting has. -/
theorem small_carry (a : ℕ) (F : Lifting p ν) : Small (ν + 2 * p + 1) (carry (p ^ a) (lifted a F)) := fun u v => by
  have le := expansion_le a F u v
  have pos := NeZero.pos (p ^ a)
  have : ((expansion p a fun i => (F i).value) u v + p ^ a / 2) / p ^ a ≤ 2 ^ (ν + 2 * p + 1) :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))
  rw [carry, map_apply, bdiv_eq_ediv]
  exact (Nat.abs_cast (R := ℤ) (((expansion p a fun i => (F i).value) u v + p ^ a / 2) / p ^ a)).trans_le
    (by exact_mod_cast this)

/-- Modulo `p ^ a`, the lifting `F` holds `E` plus the carry of the lifting `next`. -/
def Linked (a : ℕ) (F next : Lifting p ν) (E : IntMatrix ν) : Prop :=
  ∀ u v, lifted a F u v % (p ^ a : ℕ) = (E + carry (p ^ a) (lifted a next)) u v % (p ^ a : ℕ)

/-- If `E` is small, then the remainder of `F` is small, and `E` can be read off. -/
theorem Linked.decode {F next : Lifting p ν} {E : IntMatrix ν} (linked : Linked a F next E) (small : Small b E)
    (wide : ν + 2 * p + 1 ≤ b) (large : 2 ^ (b + 1 + 2) ≤ p ^ a) :
    Small (b + 1) (lowPart a F) ∧ lowPart a F - carry (p ^ a) (lifted a next) = E := by
  have small := small.add ((small_carry a next).mono wide)
  choose C multiple using fun u v => Int.ModEq.dvd (linked u v).symm
  have split : lifted a F = E + carry (p ^ a) (lifted a next) + ((p ^ a : ℕ) : ℤ) • of C :=
    Matrix.ext fun u v => eq_add_of_sub_eq' (multiple u v)
  rw [lowPart, split, small.remainder_eq large]
  exact ⟨small, add_sub_cancel_right ..⟩

/-- The matrix that the prover has to lift in order to link `E` to `next`. -/
def toLink (a : ℕ) (next : Lifting p ν) (E : IntMatrix ν) : Square (2 ^ ν) (Fin (p ^ a)) :=
  reduced _ (.of fun u v => ((E + carry (p ^ a) (lifted a next)) u v % (p ^ a : ℕ)).toNat)

theorem linked_of_agrees {F next : Lifting p ν} {E : IntMatrix ν}
    (agrees : Agrees (toLink a next E) (expansion p a fun i => (F i).value)) : Linked a F next E := fun u v => by
  have same := congrArg (Nat.cast (R := ℤ)) (agrees u v)
  simp only [toLink, reduced, map_apply, of_apply, Fin.val_ofNat, Int.natCast_mod] at same
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.2 (NeZero.ne _))), Int.emod_emod] at same
  exact same.symm

/-- The last `i` of the matrices `E` have been linked. -/
def LinksLast (a : ℕ) (E : Fin n → IntMatrix ν) (i : ℕ) (F : ℕ → Lifting p ν) : Prop :=
  ∀ t : Fin n, n ≤ t + i → Linked a (F t) (F (t + 1)) (E t)

omit [Fact p.Prime] in
theorem LinksLast.succ {E : Fin n → IntMatrix ν} {i : Fin n} {F : ℕ → Lifting p ν} {G : Lifting p ν}
    (later : LinksLast a E i F) (linked : Linked a G (F (i.rev + 1)) (E i.rev)) :
    LinksLast a E (i + 1) (Function.update F i.rev G) := fun t le => by
  have := i.val_rev
  rw [Function.update_of_ne (show t.val + 1 ≠ i.rev by omega), Function.update_apply]
  split_ifs with same
  · exact Fin.ext same ▸ linked
  · exact later t (by omega)

end

/-- The prover links any polynomial number of matrices. -/
theorem links {Γ : Type} [Context Γ] (a n : Γ → ℕ) (E : ∀ γ, Fin (n γ) → IntMatrix (logOrder γ))
    (hE : Accessible E := by checkable) (hn : Accessible n := by checkable) (short : PolySize n := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    OrAborts (Hard p) fun γ =>
      ∃ F : ℕ → Lifting p (logOrder γ), ∀ t : Fin (n γ), Linked (a γ) (F t) (F (t + 1)) (E γ t) := by
  have lifts := lift_to_descriptions fun z : Σ y : Σ γ, Fin (n γ), ℕ → Lifting p (logOrder y.1) =>
    toLink (a z.1.1) (z.2 (z.1.2.rev + 1)) (E z.1.1 z.1.2.rev)
  refine (maintains n (fun γ i F => LinksLast (p := p) (a γ) (E γ) i F)
    (lifts.mono fun _ ⟨_, agrees⟩ later => ⟨_, later.succ (linked_of_agrees agrees)⟩)).mono fun γ all => ?_
  obtain ⟨F, linked⟩ := all ⟨fun _ _ => .zero p, fun t le => absurd t.2 (not_lt.2 le)⟩
  exact ⟨F, fun t => linked t (Nat.le_add_left ..)⟩

end RigidMatrices.AlmostLinear
