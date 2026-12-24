import QuantumIdealCipher.Gates.SimulatorMemory
import QuantumIdealCipher.Gates.Reserve
import QuantumIdealCipher.Universal

/-! # The universal simulator keeps its registers in reserve

In the analysis, the first `q` circuits share one table and one pool, and each has work registers of its own. Before
call `j`, the cells and the words of the pool that no earlier circuit had are unused, and so are the work registers of
the circuits to come. So the simulator that was analyzed is one with registers in reserve (`reserves`). -/

noncomputable section
namespace QuantumIdealCipher.Growing
open Matrix Shared.Quantum Sim
set_option synthInstance.maxSize 4096

/-- A call of a placed circuit is the call of the circuit, for each value of the other registers. -/
theorem callWith_place {σ : Shape} {n : ℕ} {Z P C W R O C' W' : Type} [Fintype Z] [DecidableEq Z] [Fintype P]
    [DecidableEq P] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R] [Fintype O]
    [DecidableEq O] [Fintype C'] [DecidableEq C'] [Fintype W'] [DecidableEq W'] (p : Placement C W R O C' W')
    (F : Oracle σ (Word n)) (T : Z → OracleCircuit σ C (P ⊕ W)) (ψ) (x m r) :
    (callWith F (fun z => (T z).place (p.withQuery P)) *ᵥ ψ) (x, (p.withPort σ).join (m, r)) =
      (callWith F T *ᵥ fun u => ψ (u.1, (p.withPort σ).join (u.2, r))) (x, m) := by
  have joined (x : P → Word n) (m : OwnRegisters σ C W n) :
      withCaller x ((p.withPort σ).join (m, r)) = ((p.withQuery P).withPort σ).join (withCaller x m, r) := by
    refine Prod.ext rfl (funext (((p.withQuery P).withPort σ).word.surjective.forall.2 fun i => ?_))
    rw [Placement.join_snd_word]
    rcases i with (i | i | i) | i
    · exact (p.withPort σ).join_snd_word _ (.inl (.inl i))
    · rfl
    · exact (p.withPort σ).join_snd_word _ (.inl (.inr i))
    · exact (p.withPort σ).join_snd_word _ (.inr i)
  rw [callWith_mulVec, callWith_mulVec, joined, OracleCircuit.actsOn_place]
  refine congrArg (fun φ => (_ *ᵥ φ) _) (funext fun u => congrArg ψ (callerEquiv.symm_apply_eq.2 (Prod.ext rfl ?_)))
  exact ((joined ..).trans (congrArg (fun v => Placement.join _ (v.2, r)) (callerEquiv.apply_symm_apply (x.1, u)))).symm

theorem cells_grow (net : Network) (j : ℕ) : (net.r + 1) * j ≤ cells net j := Nat.mul_le_mul_left _ j.le_succ

theorem pool_grows (a j : ℕ) : a * j ^ 3 ≤ pool a j := Nat.mul_le_mul_left a (Nat.pow_le_pow_left j.le_succ 3)

/-! ## The shared memory -/

variable {net : Network} {a q s L n : ℕ} {S : ℕ → Type} {blank : ∀ j, S j}

variable (net a q s L n blank) in
/-- The basis states of the memory in the analysis. -/
abbrev Whole : Type := OwnRegisters net.cipherShape
  (Storage.SharedControl net s L fun j : Fin q => (Labels net.roundShape (cells net j) × Marks net (cells net j)) × S j)
  (Storage.SharedWords (storages net a blank q) s L) n

/-- The port, the table and the pool that the circuits share. -/
def lasting (z : Whole net a q s L n blank) : Lasting net s L n :=
  ((z.1.1, fun i => z.2 (.inl i)), (z.1.2.1.1, fun k => z.2 (.inr (.inl (.inl k)))), z.1.2.1.2,
    fun p => z.2 (.inr (.inl (.inr p))))

/-- The work registers of circuit `j`. -/
def passing (j : ℕ) (hj : j < q) (z : Whole net a q s L n blank) : Passing net (cells net j) (S j) n :=
  (z.1.2.2 ⟨j, hj⟩, fun w => z.2 (.inr (.inr ⟨⟨j, hj⟩, .inl (.inr w), rfl⟩)),
    fun w => z.2 (.inr (.inr ⟨⟨j, hj⟩, .inr (.inr w), rfl⟩)))

/-- Nothing has been used beyond the registers of the first `j` circuits. -/
structure UnusedFrom (j : ℕ) (z : Whole net a q s L n blank) : Prop where
  lasting : (lasting z).Unused ((net.r + 1) * j) (a * j ^ 3)
  work : ∀ i (hi : i < q), j ≤ i → ∃ dice, blankWork (blank i) dice = passing i hi z

/-- The first `j` calls have left `m`, and nothing else has been used. -/
def Before (j : ℕ) (m : Lasting net ((net.r + 1) * j) (a * j ^ 3) n) (z : Whole net a q s L n blank) : Prop :=
  shrink (lasting z) = m ∧ UnusedFrom j z

theorem cleared_iff (z : Whole net a q s L n blank) :
    Cleared (Storage.shared (storages net a blank q) s L).Starts
      (Storage.shared (storages net a blank q) s L).StartsFresh z ↔ Before 0 (nothing ..) z := by
  have initial_iff := (lasting z).initial_iff (s₀ := (net.r + 1) * 0) (L₀ := a * 0 ^ 3) rfl rfl
  constructor
  · rintro ⟨⟨request, tags, flags, idle⟩, zero⟩
    obtain ⟨empty, unused⟩ :=
      initial_iff.1 ⟨request, fun _ => zero _ id, tags, fun _ => zero _ id, flags, fun _ lower => zero _ lower⟩
    refine ⟨empty, unused, fun i hi _ => (idle ⟨i, hi⟩).imp fun _ idle => ?_⟩
    exact Prod.ext idle (Prod.ext (funext fun _ => (zero _ id).symm) (funext fun _ => (zero _ id).symm))
  · rintro ⟨empty, unused⟩
    have initial := initial_iff.2 ⟨empty, unused.lasting⟩
    choose dice work using fun j : Fin q => unused.work j j.2 (Nat.zero_le _)
    refine ⟨⟨initial.request, initial.tag, initial.flag, fun j => ⟨dice j, congrArg Prod.fst (work j)⟩⟩, ?_⟩
    rintro (i | (k | p) | ⟨j, (k | w) | p | w, own⟩) notFresh
    · exact initial.port i
    · exact initial.cell k
    · exact initial.pooled p notFresh
    · nomatch own
    · exact (congrArg (·.2.1 w) (work j)).symm
    · nomatch own
    · exact (congrArg (·.2.2 w) (work j)).symm

/-! ## The registers of one circuit -/

section Call
variable {j : ℕ} (hj : j < q) (hs : cells net j ≤ s) (hL : pool a j ≤ L)

variable (blank) in
/-- Where circuit `j` finds its registers. -/
abbrev view := Storage.share (storages net a blank q) ⟨j, hj⟩ hs hL

variable (blank n) in
/-- The registers of circuit `j`, and the others. -/
def split := ((view blank hj hs hL).placement.withPort net.cipherShape).join (A := Word n)

variable (m m' : Own net (cells net j) (pool a j) (S j) n)

theorem split_port (r) (i) : (split n blank hj hs hL (m, r)).2 (.inl i) = m.2 (.inl i) :=
  ((view blank hj hs hL).placement.withPort _).join_snd_word (m, r) (.inl (.inl i))

theorem split_own (r) (w) : (split n blank hj hs hL (m, r)).2 (.inr ((view blank hj hs hL).word w)) = m.2 (.inr w) :=
  ((view blank hj hs hL).placement.withPort _).join_snd_word (m, r) (.inl (.inr w))

theorem split_other (r) (w) (other : ∀ i, (view blank hj hs hL).word i ≠ w) :
    (split n blank hj hs hL (m, r)).2 (.inr w) = (split n blank hj hs hL (m', r)).2 (.inr w) :=
  have word (m) := ((view blank hj hs hL).placement.withPort net.cipherShape).join_snd_word (m, r) (.inr ⟨w, other⟩)
  (word m).trans (word m').symm

/-- The circuit has the first cells of the table and the middle of the pool. -/
theorem shrink_split (r) : shrink (lasting (split n blank hj hs hL (m, r))) = (apart m).1 := by
  have cell (i : Fin (cells net j)) := i.2.trans_le hs
  have word (i : Fin (pool a j)) := i.2.trans_le hL
  apply Lasting.ext
  · exact Prod.ext rfl (funext (split_port hj hs hL m r))
  · exact fun i => (dite_eq_left (cell i)).trans (dite_eq_left i.2)
  · exact fun i => (dite_eq_left (cell i)).trans (dite_eq_left i.2)
  · exact fun k => (dite_eq_left (cell k.1)).trans (split_own hj hs hL m r (.inl (.inl k)))
  · exact fun p => (dite_eq_left (word p.2)).trans (dite_eq_left p.2.2)
  · exact fun p => (dite_eq_left (word p.2)).trans (split_own hj hs hL m r (.inr (.inl p)))

/-- It has its own work registers. -/
theorem passing_split (r) : passing j hj (split n blank hj hs hL (m, r)) = (apart m).2 :=
  Prod.ext (Function.update_self ..) (Prod.ext (funext fun w => split_own hj hs hL m r (.inl (.inr w)))
    (funext fun w => split_own hj hs hL m r (.inr (.inr w))))

/-- It does not have those of another circuit. -/
theorem passing_split_of_ne (r) {i : ℕ} (hi : i < q) (ne : i ≠ j) :
    passing i hi (split n blank hj hs hL (m, r)) = passing i hi (split n blank hj hs hL (m', r)) := by
  have ne : (⟨i, hi⟩ : Fin q) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne ne
  have other (w) := split_other hj hs hL m m' r (.inr ⟨⟨i, hi⟩, w⟩) fun
    | .inl (.inl _), same | .inr (.inl _), same => Sum.inl_ne_inr same
    | .inl (.inr _), same | .inr (.inr _), same => ne (congrArg Sigma.fst (Sum.inr.inj same)).symm
  exact Prod.ext ((Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..).symm)
    (Prod.ext (funext fun _ => other _) (funext fun _ => other _))

/-- So it cannot use what is kept for later circuits. -/
theorem unusedFrom_split (r) (h : UnusedFrom (j + 1) (split n blank hj hs hL (m', r))) :
    UnusedFrom (j + 1) (split n blank hj hs hL (m, r)) where
  lasting.tag i new := ((dite_eq_right new).trans (dite_eq_right new).symm).trans (h.lasting.tag i new)
  lasting.flag p new := ((dite_eq_right new).trans (dite_eq_right new).symm).trans (h.lasting.flag p new)
  lasting.cell k new := by
    refine (split_other hj hs hL m m' r _ ?_).trans (h.lasting.cell k new)
    rintro ((k' | _) | _ | _) same <;> cases same
    exact new k'.1.2
  lasting.pooled i new := by
    refine (split_other hj hs hL m m' r _ ?_).trans (h.lasting.pooled i new)
    rintro ((_ | _) | ⟨_, i'⟩ | _) same <;> cases same
    exact new i'.2
  work i hi later := passing_split_of_ne hj hs hL m' m r hi (by omega) ▸ h.work i hi later

end Call

/-- The registers that are unused before call `j` are its new registers, and those that are unused after it. -/
theorem unusedFrom_iff {j : ℕ} (hj : j < q) (hs : cells net j ≤ s) (hL : pool a j ≤ L) (z : Whole net a q s L n blank) :
    UnusedFrom j z ↔
      ((shrink (lasting z) : Lasting net (cells net j) (pool a j) n).Unused ((net.r + 1) * j) (a * j ^ 3) ∧
        ∃ dice, blankWork (blank j) dice = passing j hj z) ∧ UnusedFrom (j + 1) z := by
  have unused := unused_iff (cells_grow net j) (pool_grows a j) hs hL (lasting z)
  constructor
  · intro h
    exact ⟨⟨(unused.1 h.lasting).1, h.work j hj le_rfl⟩, (unused.1 h.lasting).2, fun i hi _ => h.work i hi (by omega)⟩
  · rintro ⟨⟨new, work⟩, later⟩
    refine ⟨unused.2 ⟨new, later.lasting⟩, fun i hi le => ?_⟩
    obtain rfl | lt := le.eq_or_lt
    exacts [work, later.work i hi lt]

/-- **The simulator that was analyzed keeps its registers in reserve.** -/
theorem reserves [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : net.Realization n} (injective : R.request.Injective)
    (T : Circuits net a S) (hs : ∀ j < q, cells net j ≤ s) (hL : ∀ j < q, pool a j ≤ L) (O) :
    Growth.Reserves (M := fun j => Lasting net ((net.r + 1) * j) (a * j ^ 3) n)
      (fun j => R.call (T j) (R.cipher.function O)) (fun j => enlarge (blank j)) (fun _ => apart) (nothing ..)
      (sequenceOracle R.rounds.registers (fun j z => placed blank T hs hL j (R.request z))
        ((Storage.shared (storages net a blank q) s L).start n) O) q Before passing where
  start := congrArg evenOver (funext fun z => propext (cleared_iff z))
  unique _ _ _ h h' := h.1.symm.trans h'.1
  total m := by
    refine ⟨((m.port.1, ((fun _ => none, fun _ => 0), Prod.fst), fun j => (blankWork (n := n) (blank j) fun _ => 0).1),
      Sum.elim m.port.2 0), ?_, ?_, fun _ _ _ => ⟨_, rfl⟩⟩
    · exact Lasting.ext rfl (·.elim0) (·.elim0) (·.1.elim0) (·.2.elim0) (·.2.elim0)
    · constructor <;> exact fun _ _ => rfl
  call j hj := by
    let whole := split n blank hj (hs j hj) (hL j hj)
    have waiting (m r) : (∀ m, UnusedFrom (j + 1) (whole (m, r))) ↔ UnusedFrom (j + 1) (whole (m, r)) :=
      ⟨(· m), fun h m' => unusedFrom_split _ _ _ m' m r h⟩
    refine ⟨_, inferInstance, whole, fun r => ∀ m, UnusedFrom (j + 1) (whole (m, r)),
      { acts m r ψ y := ?acts
        before m r m₀ := ?before
        after m r m₁ := ?after
        junk_eq _ _ := passing_split ..
        older _ _ i hi _ := passing_split_of_ne _ _ _ _ _ _ _ hi.ne }⟩
    case acts =>
      rw [Network.Realization.call_cipher _ injective]
      simp only [sequenceOracle, placed, dite_eq_left hj, submatrix_mulVec_equiv]
      exact callWith_place (view blank hj (hs j hj) (hL j hj)).placement O
        (fun z => ((T j).given (R.request z)).place (callerApart ..)) _ (R.rounds.registers y) m r
    case before =>
      rw [waiting m, Before, unusedFrom_iff hj (hs j hj) (hL j hj), ← and_assoc, passing_split, shrink_split,
        exists_enlarge_iff (cells_grow net j) (pool_grows a j), ← shrink_split hj (hs j hj) (hL j hj) m r,
        shrink_shrink (cells_grow net j) (pool_grows a j)]
    case after =>
      rw [waiting m, ← shrink_split hj (hs j hj) (hL j hj) m r]
      rfl

end QuantumIdealCipher.Growing
