import QuantumIdealCipher.Square.Embedding

/-! # The states of the real world are symmetric

The square commutes only up to the order of the real table. That does no harm: the real world keeps its table in the
uniform superposition of all orders, and never touches the other tables. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed Joint
set_option synthInstance.maxSize 2048
variable {σ : Shape} {net : Network} {s n k : ℕ} {Z Z' V : Type}

/-- The states of the real world's memory that depend only on the set of entries in the table, which has at most `k` of
them. -/
def shuffledStates (net : Network) (s n k : ℕ) : Submodule ℂ
    (Ket (Registers (ServerControl net.roundShape s Unit) (ServerWords net.roundShape s (Fin net.r)) n)) where
  carrier :=
    {ψ | ∃ φ, AtMost k φ ∧ ∀ m, ψ m = rep (φ (m.1.1, fun i => m.2 (.inl i))) (m.1.2, fun i => m.2 (.inr i))}
  zero_mem' := ⟨0, fun _ _ _ => rfl, fun _ => (ite_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨φ, small, same⟩ ⟨φ', small', same'⟩
    refine ⟨φ + φ', fun r I big => by simp [small r I big, small' r I big], fun m => ?_⟩
    simp only [Pi.add_apply, same, same', rep]
    split_ifs <;> simp
  smul_mem' := by
    rintro a _ ⟨φ, small, same⟩
    refine ⟨a • φ, fun r I big => by simp [small r I big], fun m => ?_⟩
    simp only [Pi.smul_apply, same, rep]
    split_ifs <;> simp

theorem realStart_mem : serverStart s (ket (default, 0)) ∈ shuffledStates net s n 0 := by
  obtain ⟨φ, empty, table⟩ : ∃ φ, (∀ I, I ≠ ∅ → φ I = 0) ∧ emptyTable net.roundShape s n = rep φ :=
    ⟨_, fun _ other => ite_eq_right other, rfl⟩
  refine ⟨fun r I => (if r.1.2.2 = default then ket (default, 0) ((r.1.1, r.1.2.1), r.2) else 0) * φ I,
    fun r I big => mul_eq_zero_of_right _ (empty I (Finset.card_pos.1 big).ne_empty), fun m => ?_⟩
  rw [serverStart, table, rep, rep, mul_ite, mul_zero]

/-- A call of the real world keeps the table shuffled. -/
theorem realWorld_mem [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (round : Z → net.roundShape.Request)
    (cipher : Z' → net.cipherShape.Request) {ψ : Ket (_ × _)}
    (h : ∀ q, (fun m => ψ (q, m)) ∈ shuffledStates net s n k) (q) :
    (fun m => (eitherCall (callOp n (realWorld net s round cipher).round)
      (callOp n (realWorld net s round cipher).cipher) *ᵥ ψ) (q, m)) ∈ shuffledStates net s n (k + 2 * net.r) := by
  choose φ small same using h
  rcases q with q | q <;> simp only [eitherCall_inl, eitherCall_inr]
  · have shuffled : Shuffled k fun p => ψ (.inl p.1, p.2) :=
      ⟨fun p => φ (.inl p.1) p.2, fun _ => small _ _, fun q => same (.inl q)⟩
    obtain ⟨φ', small', same'⟩ := shuffled.serve (t := 2 * net.r) (fun z => .relay (round z))
      fun _ => Nat.mul_pos two_pos (NeZero.pos net.r)
    exact ⟨fun r => φ' (q, r), fun _ => small' _, same' q⟩
  · have shuffled : Shuffled k fun p => ψ (.inr p.1, p.2) :=
      ⟨fun p => φ (.inr p.1) p.2, fun _ => small _ _, fun q => same (.inr q)⟩
    obtain ⟨φ', small', same'⟩ := shuffled.serve (fun z => Evaluation.circuit (cipher z))
      fun _ => (Evaluation.queries_circuit _).le
    exact ⟨fun r => φ' (q, r), fun _ => small' _, same' q⟩

/-- A reordering of a filled table is filled, provided that its labels are those of some filled table. -/
theorem Table.Reorders.filled {V' : Type} [AddCommGroup V] [AddCommGroup V'] {T T' : Table σ s V} {U : Table σ s V'}
    {π : Equiv.Perm (Fin s)} {k' : ℕ} (h : T'.Reorders T π) (old : T.Filled k) (new : U.Filled k')
    (labels : T'.1 = U.1) : T'.Filled k' := by
  have occupied : T'.1.Occupied k' := labels ▸ new.occupied
  refine ⟨new.fits, occupied, fun i j e hi hj => ?_, labels ▸ new.die, fun i hi a => ?_⟩
  · exact π.injective (old.distinct _ _ e (h.cell i ▸ hi) (h.cell j ▸ hj))
  · exact (h.word _).trans (old.blank _ (by rwa [← not_lt, ← old.occupied, ← h.tag, occupied, not_lt]) a)

/-- A table with the same tags in another order represents the same set. -/
theorem rep_reorder [AddCommGroup V] {T T' : Table σ s V} {A : Set (Entry σ V)} {π : Equiv.Perm (Fin s)} (h : T.Holds A)
    (h' : T'.Holds A) (tags : T'.Reorders T π) (φ : SetState σ n) (x : Cells σ s → Word n) :
    rep φ ((T'.1, none), fun c => x (π c.1, c.2)) = rep φ ((T.1, none), x) := by
  classical
  have reorders : Table.Reorders (T'.1, fun c => x (π c.1, c.2)) (T.1, x) π := ⟨tags.tag, fun _ => rfl⟩
  obtain ⟨k, filled⟩ := h.filled.1
  obtain ⟨k', filled'⟩ := h'.filled.1
  refine if_congr (and_congr_right' ⟨?_, ?_⟩) (congrArg φ (Finset.ext fun e => ?_)) rfl
  · exact fun ⟨_, old⟩ => ⟨k, reorders.symm.filled old filled rfl⟩
  · exact fun ⟨_, old⟩ => ⟨k', reorders.filled old filled' rfl⟩
  · simp only [Table.mem_content, reorders.cell]
    exact (π.surjective.exists (p := fun i => Table.cell (T.1, x) i = some e)).symm

/-- The control values from which a query of the real world starts: no guard has run, and the cipher's table is
small. -/
def Joint.ready (J : Joint net) : Set J.Control := {c | c.passed = (fun _ => false) ∧ c ∈ J.fewCiphers}

/-- The states to which the theorem on symbolic execution is applied. -/
abbrev Joint.symmetricStates (J : Joint net) (n : ℕ) : Set (Ket (Registers J.Control J.Register n)) :=
  {φ | Symmetries.Invariant J.Reorderings J.ready φ}

/-- **The states of the real world are symmetric.** -/
theorem Setting.fillReal_mem (S : Setting net) {ψ} (h : ψ ∈ shuffledStates net S.cells n k) :
    S.fillReal n *ᵥ ψ ∈ S.joint.symmetricStates n := by
  obtain ⟨φ, -, same⟩ := h
  constructor
  · rintro _ _ _ ⟨before, after, reorders⟩ x
    refine View.fill_congr _ _ _ ?_ (iff_of_true (starts_realView after.rests) (starts_realView before.rests)) ?_
    · rw [same, same]
      refine (rep_reorder before.real after.real reorders _ fun c => x (.real c)).trans ?_
      exact congrArg (fun b => rep (φ (b, fun i => x (.work (.real i)))) _)
        (after.work.real.trans before.work.real.symm)
    · intro w
      cases w with
      | real c => exact .inl ⟨.inr c, rfl⟩
      | _ => exact .inr rfl
  · intro z outside
    rw [fillReal, View.fill, Placement.attach_mulVec]
    refine mul_eq_zero_of_right _ (by_contra fun amplitude => outside ?_)
    obtain ⟨starts, -⟩ := of_evenOver_ne_zero amplitude
    obtain ⟨tags, cursor⟩ := starts.ciphers
    exact ⟨starts.passed, fun i _ => tags i, fun u at_u => absurd (cursor.symm.trans at_u) nofun⟩

end QuantumIdealCipher
