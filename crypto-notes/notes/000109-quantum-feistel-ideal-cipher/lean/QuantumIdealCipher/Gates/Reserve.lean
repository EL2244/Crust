import QuantumIdealCipher.Gates.UniversalSimulators

/-! # A fixed memory with registers in reserve

The analysis of a growing simulator gives it all its registers from the start. This changes nothing, as long as the
registers that are not yet in use wait in their first state, and those that have been set aside are not touched again.
It is the step "Passing to a table of fixed size" in the proof of Theorem 7.9.

All the first states are uniform superpositions. So the conditions can be stated for sets of basis states (`Reserves`),
and the fixed memory keeps a value `m` as the uniform superposition of the basis states that hold it. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker

namespace Growth
variable {Q : Type} [Fintype Q] {M N G A : ℕ → Type} [∀ j, Fintype (A j)] (U : ∀ j, Op (Q × A j))
  (join : ∀ j, M j × N j → A j) (part : ∀ j, A j ≃ M (j + 1) × G j)

/-- Call number `j` joins the memory and new registers into `A j`, applies `U j`, and parts the result into memory and
junk. -/
def callOf (j : ℕ) : Matrix ((Q × M (j + 1)) × G j) ((Q × M j) × N j) ℂ :=
  of fun y x => U j (y.1.1, (part j).symm (y.1.2, y.2)) (x.1.1, join j (x.1.2, x.2))

variable (blank : M 0) (S : StatefulOracle Q) (q : ℕ) (Before : ∀ j, M j → S.Memory → Prop)
  (junk : ∀ j < q, S.Memory → G j)

/-- For call number `j`, the fixed memory splits into the registers `A j` and the rest. `Waiting` says of the rest that
its unused registers hold possible first values. -/
structure Reserves.Call {j : ℕ} (hj : j < q) {Rest : Type} (split : A j × Rest ≃ S.Memory) (Waiting : Rest → Prop) :
    Prop where
  /-- The call is `U j`, for each value of the rest. -/
  acts : ∀ a r ψ y, (S.call j *ᵥ ψ) (y, split (a, r)) = (U j *ᵥ fun p => ψ (p.1, split (p.2, r))) (y, a)
  /-- Before the call, the new registers hold anything. -/
  before : ∀ a r m, Before j m (split (a, r)) ↔ (∃ d, join j (m, d) = a) ∧ Waiting r
  /-- The next call finds its memory where this one leaves it. -/
  after : ∀ a r m, Before (j + 1) m (split (a, r)) ↔ (part j a).1 = m ∧ Waiting r
  junk_eq : ∀ a r, junk j hj (split (a, r)) = (part j a).2
  /-- The older junk is part of the rest. -/
  older : ∀ a r i (hi : i < j) a', junk i (hi.trans hj) (split (a', r)) = junk i (hi.trans hj) (split (a, r))

/-- `S` makes its first `q` calls as `callOf` does, inside one fixed memory. `Before j m z` says that `z` holds the
memory `m` for call `j`, and that all registers still in reserve hold a possible first value. -/
structure Reserves : Prop where
  start : S.start = evenOver (Before 0 blank)
  unique : ∀ m m' z, Before 0 m z → Before 0 m' z → m = m'
  total : ∀ m, ∃ z, Before 0 m z
  call : ∀ j (hj : j < q), ∃ (Rest : Type) (_ : Fintype Rest) (split : A j × Rest ≃ S.Memory) (Waiting : Rest → Prop),
    Reserves.Call U join part S q Before junk hj split Waiting

variable {U join part blank S q}

/-- The junk of the first calls is `h`. -/
def HasJunk (z : S.Memory) : ∀ j, Past G j → Prop
  | 0, _ => True
  | j + 1, h => (∀ hj, junk j hj z = h.1) ∧ HasJunk z j h.2

/-- Before call `j`, the basis state `z` holds the memory `m` and the junk `past`. -/
def Holds (j : ℕ) (m : M j) (past : Past G j) (z : S.Memory) : Prop := Before j m z ∧ HasJunk junk z j past

variable {Before junk} {j : ℕ} {z z' : S.Memory}

omit [Fintype Q] in
theorem HasJunk.congr {past : Past G j} (h : HasJunk junk z j past) (hj : j < q)
    (same : ∀ i (hi : i < j), junk i (hi.trans hj) z' = junk i (hi.trans hj) z) : HasJunk junk z' j past := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact ⟨fun hq => (same j j.lt_succ_self).trans (h.1 hq), ih h.2 (by omega) fun i _ => same i (by omega)⟩

omit [Fintype Q] in
theorem HasJunk.unique {past past' : Past G j} (h : HasJunk junk z j past) (h' : HasJunk junk z j past') (hj : j ≤ q) :
    past = past' := by
  induction j with
  | zero => rfl
  | succ j ih => exact Prod.ext ((h.1 hj).symm.trans (h'.1 hj)) (ih h.2 h'.2 (by omega))

theorem isIsometry_callOf [DecidableEq Q] [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)] [∀ j, Fintype (G j)]
    [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)] [∀ j, DecidableEq (A j)] (unitary : IsUnitary (U j))
    (injective : (join j).Injective) : IsIsometry (callOf U join part j) := by
  have joined :=
    unitary.mul (isIsometry_basisMap ((Function.injective_id.prodMap injective).comp (Equiv.prodAssoc Q _ _).injective))
  rw [mul_basisMap, IsIsometry] at joined
  rw [IsIsometry, ← joined]
  ext x x'
  exact ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Q).prodCongr (part j).symm)).sum_comp
    fun y => star (U j y _) * U j y _

namespace Reserves
variable (h : Reserves U join part blank S q Before junk)
include h

/-- A basis state holds at most one memory. -/
theorem memory_unique (hj : j ≤ q) {m m' : M j} (hm : Before j m z) (hm' : Before j m' z) : m = m' := by
  rcases j with _ | j
  · exact h.unique m m' z hm hm'
  obtain ⟨Rest, _, split, Waiting, call⟩ := h.call j hj
  obtain ⟨⟨a, r⟩, rfl⟩ := split.surjective z
  exact ((call.after a r m).1 hm).1.symm.trans ((call.after a r m').1 hm').1

/-- Every memory is held, with any junk. -/
theorem exists_holds (hj : j ≤ q) : Nonempty (M j) ∧ ∀ m past, ∃ z, Holds Before junk j m past z := by
  induction j with
  | zero => exact ⟨⟨blank⟩, fun m _ => (h.total m).imp fun _ before => ⟨before, trivial⟩⟩
  | succ j ih =>
    obtain ⟨⟨m₀⟩, ih⟩ := ih (by omega)
    obtain ⟨Rest, _, split, Waiting, call⟩ := h.call j hj
    refine ⟨(h.total blank).elim fun z _ => ⟨(part j (split.symm z).1).1⟩, fun m past => ?_⟩
    -- We take a basis state with the older junk, and change the registers of call `j`.
    obtain ⟨⟨a, r⟩, before, older⟩ := split.surjective.exists.1 (ih m₀ past.2)
    refine ⟨split ((part j).symm (m, past.1), r), ?_, fun _ => ?_, older.congr hj fun i hi => call.older a r i hi _⟩
    · exact (call.after ..).2 ⟨by simp, ((call.before ..).1 before).2⟩
    · simp [call.junk_eq]

variable [DecidableEq Q] [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)] [∀ j, Fintype (G j)] [∀ j, Fintype (N j)]
  [∀ j, Nonempty (N j)] [∀ j, DecidableEq (A j)] (injective : ∀ j, (join j).Injective)
include injective

/-- On the uniform superpositions of the states that hold a memory, a call acts by the Kraus operators of `callOf`. -/
theorem call_mul (hj : j < q) (past : Past G j) :
    S.call j * (1 : Op Q) ⊗ₖ (of fun z m => evenOver (Holds Before junk j m past) z) =
      ∑ g, (1 : Op Q) ⊗ₖ (of fun z m => evenOver (Holds Before junk (j + 1) m (g, past)) z) *
        Growth.branch (callOf U join part j) (uniformKet (N j)) g := by
  classical
  obtain ⟨Rest, _, split, Waiting, call⟩ := h.call j hj
  -- The states before and after the call are tensor products, with the same factor on the rest.
  let Others (r : Rest) := Waiting r ∧ ∀ a, HasJunk junk (split (a, r)) j past
  have others (a r) : Others r ↔ Waiting r ∧ HasJunk junk (split (a, r)) j past :=
    and_congr_right' ⟨(· a), fun has a' => has.congr hj fun i hi => call.older a r i hi a'⟩
  have factor {E : A j → Prop} {F : S.Memory → Prop} (iff : ∀ a r, F (split (a, r)) ↔ E a ∧ Others r) (a r) :
      evenOver F (split (a, r)) = evenOver E a * evenOver Others r := by
    simpa using (evenOver_mul split.symm (E := E) (F := Others) (G := F)
      (split.surjective.forall.2 (by simpa using iff)) (split (a, r))).symm
  have before (m a r) : evenOver (Holds Before junk j m past) (split (a, r)) =
      (basisMap (fun d => join j (m, d)) *ᵥ uniformKet (N j)) a * evenOver Others r := by
    rw [← evenOver_range (f := fun d => join j (m, d)) fun _ _ same => (Prod.mk.inj (injective j same)).2]
    exact factor (fun a r => by rw [Holds, call.before, others a, and_assoc]) a r
  have after (m g a r) : evenOver (Holds Before junk (j + 1) m (g, past)) (split (a, r)) =
      ket ((part j).symm (m, g)) a * evenOver Others r := by
    rw [← evenOver_eq]
    refine factor (fun a r => ?_) a r
    rw [Holds, call.after, others a, HasJunk, forall_prop_of_true hj, call.junk_eq, Equiv.eq_symm_apply, Prod.ext_iff]
    exact and_and_and_comm
  ext ⟨y, z⟩ ⟨x, m⟩
  obtain ⟨⟨a, r⟩, rfl⟩ := split.surjective z
  obtain ⟨⟨m', g⟩, rfl⟩ := (part j).symm.surjective a
  refine (call.acts _ r _ y).trans ?_
  simp only [Matrix.sum_apply, Matrix.mul_apply, kroneckerMap_apply, of_apply, before, after]
  suffices ∑ a, U j (y, (part j).symm (m', g)) (x, a) *
      ((∑ d, basisMap (fun d => join j (m, d)) a d * uniformKet (N j) d) * evenOver Others r) =
      (∑ d, U j (y, (part j).symm (m', g)) (x, join j (m, d)) * uniformKet (N j) d) * evenOver Others r by
    simpa [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ket_def, Growth.branch, callOf, ite_and,
      mul_comm (evenOver Others r)] using this
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [basisMap_apply, mul_assoc]

/-- **A simulator with registers in reserve is a growing simulator.** -/
theorem keeps : Keeps (fun j => Growth.branch (callOf U join part j) (uniformKet (N j))) blank S q
    fun j past => of fun z m => evenOver (Holds Before junk j m past) z where
  isometry j hj := Matrix.ext fun p p' => by
    obtain rfl | different := eq_or_ne p p'
    · rw [one_apply_eq]
      exact (braket_self _).trans (congrArg _ (isState_evenOver ((h.exists_holds hj).2 p.1 p.2)))
    rw [one_apply_ne different, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => not_not.1 fun ne => different ?_
    simp only [conjTranspose_apply, of_apply, mul_eq_zero, star_eq_zero, not_or] at ne
    obtain ⟨before, has⟩ := of_evenOver_ne_zero ne.1
    obtain ⟨before', has'⟩ := of_evenOver_ne_zero ne.2
    exact Prod.ext (h.memory_unique hj before before') (has.unique has' hj)
  start z := by
    rw [h.start, of_apply]
    exact congrArg (evenOver · z) (funext fun _ => (and_true _).symm)
  call _ hj past := h.call_mul injective hj past

end Reserves
end Growth

variable {α : Type} [Coded α] {Q X Y : α → Type} {M N G A : α → ℕ → Type} [∀ a j, Coded (M a j)]
  [∀ a j, Coded (G a j)] [∀ a j, Coded (N a j)] [∀ a j, Coded (A a j)]

/-- The registers of a growing simulator are of polynomial size, and are joined and parted in polynomial time. -/
structure Growth.PRegisters (join : ∀ a j, M a j × N a j → A a j) (part : ∀ a j, A a j ≃ M a (j + 1) × G a j)
    (blank : ∀ a, M a 0) : Prop where
  memory : Stored enc fun p : α × ℕ => M p.1 p.2
  junk : Stored enc fun p : α × ℕ => G p.1 p.2
  new : Stored enc fun p : α × ℕ => N p.1 p.2
  blank : PTime enc blank
  joins : PEmbedding enc fun p : α × ℕ => join p.1 p.2
  parts : PEmbedding enc fun p : α × ℕ => (part p.1 p.2).symm

variable [∀ a, Coded (Q a)] [∀ a, Fintype (Q a)] [∀ a, DecidableEq (Q a)] [∀ a, Layout (Q a)]
  [∀ a, Layout (X a)] [∀ a, Layout (Y a)] [∀ a, AddCommGroup (Y a)]
  [∀ a j, Fintype (M a j)] [∀ a j, DecidableEq (M a j)] [∀ a j, Fintype (G a j)] [∀ a j, DecidableEq (G a j)]
  [∀ a j, Fintype (N a j)] [∀ a j, DecidableEq (N a j)] [∀ a j, Nonempty (N a j)]
  [∀ a j, Fintype (A a j)] [∀ a j, DecidableEq (A a j)]

/-- If the calls are efficient, then one sequence of circuits behaves almost like the simulator with registers in
reserve, for any number `q` of calls. -/
theorem exists_universalSimulator_of_reserves {queries : α × ℕ → ℕ} {fixed k : α → ℕ} {blank : ∀ a, M a 0}
    {U : ∀ a, (X a → Y a) → ∀ j, Op (Q a × A a j)} {join : ∀ a j, M a j × N a j → A a j}
    {part : ∀ a j, A a j ≃ M a (j + 1) × G a j} (layout : CallLayout enc Q X Y fixed)
    (registers : Growth.PRegisters join part blank)
    (efficient : EfficientOp enc (fun _ f => queryGate f) True (fun (p : α × ℕ) f => U p.1 f p.2) queries)
    (unitary : ∀ a f j, IsUnitary (U a f j)) (keeps : ∀ a f j, KeepsStart (fixed a) (U a f j))
    (prepared :
      Prepared enc (fun (p : α × ℕ) (f : X p.1 → Y p.1) => queryGate f) (fun p => uniformKet (N p.1 p.2)) (k ·.1)) :
    ∃ S, UniversalSimulator.Efficient Q X Y S queries ∧
      ∀ a q f T Before junk, Growth.Reserves (U a f) (join a) (part a) (blank a) T q Before junk →
        Growth.Close ((S a).withOracle q f) T q (3 * q / 2 ^ k a) := by
  obtain ⟨hM, hG, hN, hblank, joins, parts⟩ := registers
  have hQ := layout.caller.stored.pull (e' := enc) (fun p : α × ℕ => p.1) (show PTime enc Prod.fst by ptime)
  have calls := efficient.restrict (V := fun p f => Growth.callOf (U p.1 f) (join p.1) (part p.1) p.2)
    joins.on_last_two parts.on_last_two ((hQ.prod hM).prod hN) ((hQ.prod (hM.pull _ ptree_next_call)).prod hG)
    (fun _ _ _ _ => rfl) fun p _ z _ _ => ⟨((z.1, (part p.1 p.2 z.2).1), (part p.1 p.2 z.2).2), by simp⟩
  obtain ⟨S, hS, close⟩ := exists_universalSimulator layout hM hG hblank
    (U := fun a f => Growth.callOf (U a f) (join a) (part a)) (fresh := fun a j => uniformKet (N a j)) calls
    (fun a f j => Growth.isIsometry_callOf (unitary a f j) (joins.injective (a, j)))
    (fun a f j _ _ ne => keeps a f j _ _ ne) prepared fun _ _ => isState_uniformKet
  exact ⟨S, hS, fun a q f T _ _ reserves => close a q f T _ (reserves.keeps fun j => joins.injective (a, j))⟩

end QuantumIdealCipher
