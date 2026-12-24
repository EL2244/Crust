import ShiftConjugacy.Definitions
/-! The obstruction group: when a sequence of residues has class 0, and how large the group is. -/
namespace ShiftConjugacy
variable {o : ℕ → ℕ} {r s : ∀ m : ℕ, ZMod m} {k q : ℕ}

/-- `Ob.mk` as a homomorphism. -/
noncomputable def Ob.mkHom (o : ℕ → ℕ) : (∀ m : ℕ, ZMod m) →+ Ob o := AddMonoidHom.mk' (Ob.mk o) fun _ _ => rfl

@[simp] theorem Ob.mk_zero : Ob.mk o 0 = 0 := rfl
@[simp] theorem Ob.mk_add : Ob.mk o (r + s) = Ob.mk o r + Ob.mk o s := rfl

/-- Only the residues at missing periods matter. -/
theorem Ob.mk_congr (h : ∀ m, 0 < m → o m = 0 → r m = s m) : Ob.mk o r = Ob.mk o s :=
  congrArg QuotientAddGroup.mk (funext fun m => h m.1 m.2.1 m.2.2)

/-- An exchange that is available has class 0. -/
theorem Ob.mk_halfTurns (h : 2 ≤ o k) : Ob.mk o (halfTurns k) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨k, h, rfl⟩)

/-- Two half turns make a full turn. -/
theorem halfTurns_add_self (k m : ℕ) : halfTurns k m + halfTurns k m = 0 := by
  unfold halfTurns
  split_ifs with h
  · obtain ⟨i, h⟩ := h
    have even : m = 2 * (2 ^ i * k) := by rw [h]; ring
    rw [← Nat.cast_add, show m / 2 + m / 2 = m by omega, ZMod.natCast_self]
  · exact add_zero 0

/-- The class is 0 exactly when some exchanges account for the residues at all the missing periods. -/
theorem Ob.mk_eq_zero : Ob.mk o r = 0 ↔
    ∃ lengths : List ℕ, (∀ k ∈ lengths, 2 ≤ o k) ∧ ∀ m, 0 < m → o m = 0 → r m = (lengths.map (halfTurns · m)).sum := by
  constructor
  · intro h
    suffices ∀ s ∈ AddSubgroup.closure {s | ∃ k, 2 ≤ o k ∧ s = fun m : Missing o => halfTurns k m.1},
        ∃ lengths : List ℕ, (∀ k ∈ lengths, 2 ≤ o k) ∧ ∀ m : Missing o, s m = (lengths.map (halfTurns · m.1)).sum by
      obtain ⟨l, hl, e⟩ := this _ ((QuotientAddGroup.eq_zero_iff _).1 h)
      exact ⟨l, hl, fun m h h' => e ⟨m, h, h'⟩⟩
    intro s hs
    induction hs using AddSubgroup.closure_induction with
    | mem s hs => obtain ⟨k, hk, rfl⟩ := hs; exact ⟨[k], by simpa, by simp⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add s s' _ _ ih ih' =>
      obtain ⟨l, hl, e⟩ := ih
      obtain ⟨l', hl', e'⟩ := ih'
      exact ⟨l ++ l', List.forall_mem_append.2 ⟨hl, hl'⟩, fun m => by simp [e m, e' m]⟩
    | neg s _ ih =>
      obtain ⟨l, hl, e⟩ := ih
      refine ⟨l, hl, fun m => ?_⟩
      rw [Pi.neg_apply, e m, neg_eq_iff_add_eq_zero, ← List.sum_map_add]
      simp [halfTurns_add_self]
  · rintro ⟨l, hl, e⟩
    rw [Ob.mk_congr (s := fun m => (l.map (halfTurns · m)).sum) e]
    clear e
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.forall_mem_cons] at hl
      exact (Ob.mk_add (r := halfTurns k) (s := fun m => (l.map (halfTurns · m)).sum)).trans
        (by rw [Ob.mk_halfTurns hl.1, ih hl.2, add_zero])

/-- If the missing periods are less than `q`, a class is given by `q` numbers less than `q`. -/
theorem Ob.exists_surjective (h : ∀ k, q ≤ k → 0 < o k) : ∃ f : (Fin q → Fin q) → Ob o, Function.Surjective f := by
  classical
  have small (m : Missing o) : m.1 < q := not_le.1 fun hm => (h _ hm).ne' m.2.2
  refine ⟨fun v => QuotientAddGroup.mk fun m => ((v ⟨m.1, small m⟩ : ℕ) : ZMod m.1), fun c => ?_⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  have (m : Missing o) : NeZero m.1 := ⟨m.2.1.ne'⟩
  refine ⟨fun m =>
      if hm : 0 < m.1 ∧ o m.1 = 0 then ⟨(r ⟨m, hm⟩).val, (@ZMod.val_lt _ (this ⟨m, hm⟩) _).trans m.2⟩ else m,
    congrArg QuotientAddGroup.mk (funext fun m => ?_)⟩
  simp only [dite_eq_left m.2]
  exact ZMod.natCast_zmod_val _

theorem Ob.finite (h : ∀ k, q ≤ k → 0 < o k) : Finite (Ob o) :=
  let ⟨f, hf⟩ := Ob.exists_surjective h; .of_surjective f hf

theorem Ob.card_le (h : ∀ k, q ≤ k → 0 < o k) : Nat.card (Ob o) ≤ q ^ q := by
  obtain ⟨f, hf⟩ := Ob.exists_surjective h
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hf

end ShiftConjugacy
