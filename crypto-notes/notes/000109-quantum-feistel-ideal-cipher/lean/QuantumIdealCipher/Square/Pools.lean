import QuantumIdealCipher.Compiler.Machine

/-! # The height of a pool

The flags of a pool determine its height, so a circuit can read the height and lower it. -/

noncomputable section
namespace QuantumIdealCipher.Pool
variable {L : ℕ} {h h' : ℤ}

theorem position_eq_iff {p q : Pool L} : p.position = q.position ↔ p = q := by
  obtain ⟨_ | _, i⟩ := p <;> obtain ⟨_ | _, j⟩ := q <;> simp [position, Fin.ext_iff] <;> omega

theorem exists_at_position (low : -L ≤ h) (high : h < L) : ∃ p : Pool L, p.position = h := by
  rcases le_or_gt 0 h with sign | sign
  · refine ⟨(true, ⟨h.toNat, by omega⟩), ?_⟩
    simp only [position, ite_true]
    omega
  · refine ⟨(false, ⟨(-h - 1).toNat, by omega⟩), ?_⟩
    simp only [position, Bool.false_eq_true, ite_false]
    omega

/-- Two heights in the range of the pool are equal if the same registers lie above them. -/
theorem height_ext (range : |h| ≤ L) (range' : |h'| ≤ L) (same : ∀ p : Pool L, h ≤ p.position ↔ h' ≤ p.position) :
    h = h' := by
  rw [abs_le] at range range'
  by_contra different
  obtain ⟨p, lower⟩ := exists_at_position (L := L) (h := min h h') (by omega) (by omega)
  have := same p
  omega

theorem height_eq_of_flags (range : |h| ≤ L) (range' : |h'| ≤ L) (same : flags L h = flags L h') : h = h' :=
  height_ext range range' fun p => decide_eq_decide.1 (congrFun same p)

theorem flags_add_injective {k : ℤ} (hk : k = 0 ∨ k = 1) :
    Function.Injective fun p : Pool L => flags L (p.position + k) := by
  intro p q same
  have atP := decide_eq_decide.1 (congrFun same p)
  have atQ := decide_eq_decide.1 (congrFun same q)
  exact position_eq_iff.1 (by omega)

theorem exists_lowering (L : ℕ) : ∃ π : Equiv.Perm (Pool L → Bool),
    ∀ p : Pool L, π (flags L (p.position + 1)) = flags L (p.position + 0) :=
  Equiv.Perm.exists_extending_pair _ _ (flags_add_injective (.inr rfl)) (flags_add_injective (.inl rfl))

/-- A permutation of the flags that lowers the height by one. -/
def lowering : Equiv.Perm (Pool L → Bool) := (exists_lowering L).choose

theorem lowering_flags (p : Pool L) : lowering (flags L (p.position + 1)) = flags L p.position := by
  simpa only [lowering, add_zero] using (exists_lowering L).choose_spec p

/-- The highest register that holds zero, according to the flags. -/
def lastZero : (Pool L → Bool) → Option (Pool L) := Function.partialInv fun p => flags L (p.position + 1)

theorem lastZero_flags (p : Pool L) : lastZero (flags L (p.position + 1)) = some p :=
  Function.partialInv_left (flags_add_injective (.inr rfl)) p

end QuantumIdealCipher.Pool
