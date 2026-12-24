import QuantumIdealCipher.Gates.Growth
import QuantumIdealCipher.Gates.CircuitSimulators

/-! # A growing simulator made of circuits

On the simulator's qubits stand the memory, and behind it the junk of the earlier calls, the latest first. A circuit
replaces the memory by the new memory and its own junk, and pushes the older junk back without looking at it. Such
circuits are exactly the growing simulator (`exists_universalSimulator_behaves`). If the calls need new registers in
states that can only be approximated, the circuits are close to it (`exists_universalSimulator`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity Growth
open scoped Kronecker

/-! ## The trail of junk -/

namespace Growth
variable {G : ℕ → Type} [∀ j, Coded (G j)]

/-- The junk of the first calls, written out with the latest first. -/
def trail : ∀ j, Past G j → List Bool
  | 0, _ => []
  | j + 1, h => encode h.1 ++ trail j h.2

theorem trail_injective {l l' : List Bool} : ∀ {j} {h h' : Past G j}, trail j h ++ l = trail j h' ++ l' → h = h'
  | 0, _, _, _ => rfl
  | j + 1, h, h', same => by
    rw [trail, trail, List.append_assoc, List.append_assoc] at same
    obtain ⟨latest, older⟩ := Complexity.Tree.word_append_inj same
    exact Prod.ext (enc_injective latest) (trail_injective older)

theorem length_trail_le {b : ℕ → ℕ} (short : ∀ j (g : G j), (encode g).length ≤ b j) (j : ℕ) (h : Past G j) :
    (trail j h).length ≤ ((List.range j).map b).sum := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => simpa [trail, List.range_succ, add_comm] using add_le_add (short j h.1) (ih h.2)

end Growth

section
variable {α : Type} {e : α → Complexity.Tree} {F Z Z' : α → Type} [∀ a, Coded (Z a)] [∀ a, Coded (Z' a)]

/-- The standard code, except that the value with the code of `blank` is written as a zero. -/
def writeFrom {B Z : Type} [Coded B] [Coded Z] (blank : B) (z : Z) : List Bool :=
  if encode z = encode blank then [false] else true :: encode z

theorem Stored.format_writeFrom (h : Stored e Z) {blank : ∀ a, Z' a} (hblank : PTime e blank) :
    Format e fun a (z : Z a) => writeFrom (blank a) z where
  computed := by
    unfold writeFrom
    ptime
  short := by
    obtain ⟨b, hb, short⟩ := h.format.short
    refine ⟨_, hb.add (.const 1), fun a z => ?_⟩
    unfold writeFrom
    split_ifs
    exacts [Nat.le_add_left .., Nat.succ_le_succ (short a z)]
  read := by
    have := h.recognized
    refine ⟨fun a l => ofPrefix (Z a) (if l.head? = some false then encode (blank a) else l.tail), by ptime, ?_⟩
    intro a z rest
    by_cases same : encode z = encode (blank a)
    · simpa [writeFrom, same] using ofPrefix_encode z
    · simp [writeFrom, same, ofPrefix_append]

/-- An efficient operator leaves alone any string of at most `b` bits that is written behind its data. -/
theorem EfficientOp.exists_code_before [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Fintype (Z' a)]
    [∀ a, DecidableEq (Z' a)] {O : ∀ a, F a → QGate} {quantum : Prop} {U : ∀ a, F a → Matrix (Z' a) (Z a) ℂ}
    {q b : α → ℕ} (h : EfficientOp e O quantum U q) {inp : ∀ a, Z a → List Bool} {out : ∀ a, Z' a → List Bool}
    (hi : Format e inp) (ho : Format e out) (hb : PTime e b) :
    ∃ (code : α → Code) (size : α → ℕ), PTime e code ∧ PTime e size ∧ ∀ a (l : List Bool), l.length ≤ b a →
      (code a).Applies (size a) (O a) quantum (inp a · ++ l) (out a · ++ l) (U a) (q a) := by
  have rest := PLayout.word hb
  obtain ⟨code, size, hcode, hsize, applies⟩ := (h.beside _ rest.stored).reformat (h.input.prod rest.stored).format
    (h.output.prod rest.stored).format (hi.append rest.format) (ho.append rest.format)
  refine ⟨code, size, hcode, hsize, fun a l short => ⟨(applies a).queries_eq, (applies a).gates, fun f N room => ?_⟩⟩
  -- The string, filled up with zeros, is a word `w`.
  obtain ⟨w, hw⟩ := exists_word_bits (pad (b a) l)
  have filled : List.ofFn (Layout.bits w) = l ++ List.replicate (b a - l.length) false :=
    (congrArg List.ofFn hw).trans (ofFn_pad short)
  have stays : U a f ⊗ₖ (1 : Op _) * basisMap (fun z : Z a => (z, w)) = basisMap (fun z : Z' a => (z, w)) * U a f :=
    mul_basisMap_eq (fun _ _ same => (Prod.mk.inj same).1) (by simp) fun z _ ne =>
      ⟨z.1, Prod.ext rfl (not_not.1 (mt (one_apply_ne (α := ℂ)) (right_ne_zero_of_mul ne))).symm⟩
  simpa only [Code.Carries, filled, ← List.append_assoc, pad_append_zeros] using
    ((applies a).carries f N room).restrict stays

end

/-! ## Claiming qubits

A universal simulator has the qubits that its circuits mention. So a circuit mentions one more than it needs. -/

/-- Two NOT gates on the qubit `i`. -/
def Code.claim (i : ℕ) : Code := .ofFlips [(i, none), (i, none)]

theorem Code.matrix_claim {i N : ℕ} {O : QGate} (h : i < N) : (claim i).matrix O N = 1 := by
  choose z hz using exists_qubits (N := N)
  have valid : Flip.Valid N (i, none) := ⟨h, trivial⟩
  have twice (x) : flips [(i, none), (i, none)] (z x) = z x := valid.run_run
  have effect := matrix_ofFlips (O := O) (l := [(i, none), (i, none)]) (by simpa using valid) z
  simp only [twice, hz] at effect
  rwa [← Function.id_def, basisMap_id, Matrix.mul_one] at effect

/-- The circuits `code j`, each with at least `need j` qubits of memory. -/
def UniversalSimulator.claiming (code : ℕ → Code) (need : ℕ → ℕ) : UniversalSimulator :=
  ⟨fun j => code j ++ Code.claim (need j)⟩

theorem UniversalSimulator.withOracle_claiming {Q X Y : Type} [Fintype Q] [DecidableEq Q] [Layout Q] [Layout X]
    [Layout Y] [AddCommGroup Y] (code : ℕ → Code) (need : ℕ → ℕ) (q : ℕ) (f : X → Y) : ∃ m, (∀ j < q, need j ≤ m) ∧
      (claiming code need).withOracle (Q := Q) q f =
        ⟨Fin m → Bool, zeros, fun j => if j < q then (code j).op f else 1⟩ := by
  unfold withOracle
  generalize hm : ∑ j ∈ Finset.range q, (List.flatMap _ _).sum + 1 = m
  have room (j) (hj : j < q) : need j < m := by
    refine hm ▸ Nat.lt_succ_of_le
      (le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)))
    simp [claiming, Code.claim, Code.ofFlips, Flip.gate]
    omega
  refine ⟨m, fun j hj => (room j hj).le, congrArg _ (funext fun j => if_ctx_congr .rfl (fun hj => ?_) fun _ => rfl)⟩
  rw [Code.op, ← Code.matrix, claiming, Code.matrix_append,
    Code.matrix_claim (N := width (Q × (Fin m → Bool))) (Nat.lt_add_left _ (room j hj)), Matrix.one_mul]
  rfl

/-! ## The circuits -/

variable {α : Type} [Coded α] (Q X Y : α → Type) [∀ a, Fintype (Q a)] [∀ a, DecidableEq (Q a)] [∀ a, Layout (Q a)]
  [∀ a, Layout (X a)] [∀ a, Layout (Y a)] [∀ a, AddCommGroup (Y a)]

/-- The circuits are written in polynomial time, have no T gates, make the given numbers of queries, and form a valid
oracle. -/
structure UniversalSimulator.Efficient (S : α → UniversalSimulator) (queries : α × ℕ → ℕ) : Prop where
  generated : Generated S
  uses : ∀ a j, ((S a).call j).Uses 4
  queries_eq : ∀ a j, ((S a).call j).queries = queries (a, j)
  valid : ∀ a q (f : X a → Y a), ((S a).withOracle (Q := Q a) q f).IsValid

theorem ptree_next_call : PTree enc fun p : α × ℕ => enc (p.1, p.2 + 1) :=
  show PTime enc fun p : α × ℕ => (p.1, p.2 + 1) by ptime

variable {Q X Y} {M N G : α → ℕ → Type} [∀ a, Coded (Q a)]
  [∀ a j, Coded (M a j)] [∀ a j, Fintype (M a j)] [∀ a j, DecidableEq (M a j)]
  [∀ a j, Coded (G a j)] [∀ a j, Fintype (G a j)] [∀ a j, DecidableEq (G a j)]
  {queries : α × ℕ → ℕ} {fixed : α → ℕ} {blank : ∀ a, M a 0} (layout : CallLayout enc Q X Y fixed)
  (hM : Stored enc fun p : α × ℕ => M p.1 p.2) (hG : Stored enc fun p : α × ℕ => G p.1 p.2) (hblank : PTime enc blank)

variable (Q blank) in
/-- What stands on the simulator's qubits before call `j`: clean qubits for the caller's register, the memory, and the
junk. Before the first call it is all zeros. -/
def Growth.tape (a : α) (j : ℕ) (past : Past (G a) j) (z : M a j) : List Bool :=
  List.replicate (width (Q a)) false ++ (writeFrom (blank a) z ++ trail j past)

include layout hM hG hblank

section Exact
variable {K : ∀ a, (X a → Y a) → ∀ j, G a j → Matrix (Q a × M a (j + 1)) (Q a × M a j) ℂ}
  (efficient : EfficientOp enc (fun _ f => queryGate f) True
    (fun (p : α × ℕ) f => of fun (y : Q p.1 × M p.1 (p.2 + 1) × G p.1 p.2) x => K p.1 f p.2 y.2.2 (y.1, y.2.1) x)
    queries) (keeps : ∀ a f j g, KeepsStart (fixed a) (K a f j g))

set_option linter.unusedSectionVars false in
/-- Polynomially many qubits hold the tape, which tells the memory and the junk. -/
theorem exists_room_for_tape : ∃ length : α × ℕ → ℕ, PTime enc length ∧ ∀ a j, ∀ m ≥ length (a, j),
    Function.Injective fun z : M a j × Past (G a) j => pad m (tape Q blank a j z.2 z.1) := by
  have format := hM.format_writeFrom (blank := fun p => blank p.1) (hblank.at (by ptime))
  obtain ⟨memory, hmemory, memoryShort⟩ := format.exists_bound
  obtain ⟨junk, hjunk, junkShort⟩ := hG.format.exists_bound
  refine ⟨fun p => width (Q p.1) + (memory p + ((List.range p.2).map fun i => junk (p.1, i)).sum),
    .addNat (layout.caller.width.at (by ptime)) (hmemory.addNat (.listSumNat (.map (by ptime) (hjunk.at (by ptime))))),
    fun a j m room x y same => ?_⟩
  have fits (z : M a j × Past (G a) j) : (tape Q blank a j z.2 z.1).length ≤ m := by
    simp only [tape, List.length_append, List.length_replicate]
    exact le_trans (add_le_add le_rfl (add_le_add (memoryShort (a, j) _) (length_trail_le (junkShort ⟨a, ·⟩) ..))) room
  have lists := (ofFn_pad (fits x)).symm.trans ((congrArg List.ofFn same).trans (ofFn_pad (fits y)))
  simp only [tape, List.append_assoc, List.append_cancel_left_eq] at lists
  have memories : x.1 = y.1 := format.eq_of_append_eq (a := (a, j)) lists
  rw [memories] at lists
  exact Prod.ext memories (trail_injective (List.append_cancel_left lists))

include efficient keeps

/-- Circuit number `j` applies the Kraus operators of call `j` to the tape. -/
theorem exists_circuits_on_tape : ∃ (code : α × ℕ → Code) (size : α × ℕ → ℕ), PTime enc code ∧ PTime enc size ∧
    (∀ p, (code p).Uses 4) ∧ ∀ a j, (code (a, j)).queries = queries (a, j) ∧ ∀ f, ∀ m ≥ size (a, j),
      IsUnitary ((code (a, j)).op f : Op (Q a × (Fin m → Bool))) ∧ ∀ past,
        (code (a, j)).op f * (1 : Op (Q a)) ⊗ₖ basisMap (fun z => pad m (tape Q blank a j past z)) =
          ∑ g, (1 : Op (Q a)) ⊗ₖ basisMap (fun z => pad m (tape Q blank a (j + 1) (g, past) z)) * K a f j g := by
  have hQ := layout.caller.pull (e' := enc) (fun p : α × ℕ => p.1) (show PTime enc Prod.fst by ptime)
  have hfixed : PTime enc fun p : α × ℕ => fixed p.1 := layout.ptime_fixed.at (by ptime)
  have before := hM.format_writeFrom (blank := fun p => blank p.1) (hblank.at (by ptime))
  have after := (before.pull _ ptree_next_call).append hG.format
  obtain ⟨junk, hjunk, junkShort⟩ := hG.format.exists_bound
  have htrail : PTime enc fun p : α × ℕ => ((List.range p.2).map fun i => junk (p.1, i)).sum :=
    .listSumNat (.map (by ptime) (hjunk.at (by ptime)))
  obtain ⟨code, size, hcode, hsize, applies⟩ :=
    efficient.exists_code_before (hQ.format.append before) (hQ.format.append after) htrail
  refine ⟨_, _, ptime_called hcode hfixed hQ.width, hsize.addNat hQ.width,
    fun p => (applies p [] (Nat.zero_le _)).uses.called _ _, fun a j =>
    ⟨(Code.queries_called ..).trans (applies _ [] (Nat.zero_le _)).queries_eq, fun f m room => ?_⟩⟩
  have wide : width (Q a) ≤ m := le_of_add_le_right room
  refine ⟨layout.isUnitary_called wide _ f, fun past => ?_⟩
  have carries := (applies (a, j) _ (length_trail_le (junkShort ⟨a, ·⟩) j past)).carries f m (le_of_add_le_left room)
  simp only [List.append_assoc] at carries
  refine (layout.op_called wide (inp := fun z : M a j => writeFrom (blank a) z ++ trail j past)
    (out := fun z : M a (j + 1) × G a j => writeFrom (blank a) z.1 ++ (encode z.2 ++ trail j past)) carries
    fun _ _ ne => keeps a f j _ _ _ ne).trans (Matrix.ext fun y x => ?_)
  rw [Matrix.sum_apply, Matrix.mul_apply, ← (Equiv.prodAssoc _ _ _).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- **A growing simulator with efficient calls is made of circuits.** -/
theorem exists_universalSimulator_behaves : ∃ S, UniversalSimulator.Efficient Q X Y S queries ∧
    ∀ a q f, Behaves (K a f) (blank a) ((S a).withOracle q f) q := by
  obtain ⟨length, hlength, apart⟩ := exists_room_for_tape layout hM hG hblank
  obtain ⟨code, size, hcode, hsize, uses, calls⟩ := exists_circuits_on_tape layout hM hG hblank efficient keeps
  have hnext := hlength.pull _ ptree_next_call
  let need (a : α) (j : ℕ) := size (a, j) + (length (a, j) + length (a, j + 1))
  let S (a : α) := UniversalSimulator.claiming (code ⟨a, ·⟩) (need a)
  have valid (a q) (f : X a → Y a) : ((S a).withOracle (Q := Q a) q f).IsValid := by
    obtain ⟨m, room, eq⟩ := UniversalSimulator.withOracle_claiming (Q := Q a) (code ⟨a, ·⟩) (need a) q f
    refine eq ▸ ⟨isState_ket _, fun j => ?_⟩
    dsimp only
    split_ifs with hj
    exacts [((calls a j).2 f m (le_of_add_le_left (room j hj))).1, isUnitary_one]
  have generated : UniversalSimulator.Generated S := PTime.polyTime <| by
    dsimp only [S, need, UniversalSimulator.claiming, Code.claim]
    ptime
  refine ⟨S, ⟨generated, fun a j => (uses (a, j)).append (Code.uses_ofFlips.mono (by decide)),
    by simp [S, UniversalSimulator.claiming, Code.claim, calls], valid⟩, fun a q f => ?_⟩
  rcases q.eq_zero_or_pos with rfl | pos
  · exact .zero _ _ (valid a 0 f).start_isState
  obtain ⟨m, room, eq⟩ := UniversalSimulator.withOracle_claiming (Q := Q a) (code ⟨a, ·⟩) (need a) q f
  have fits : ∀ j ≤ q, length (a, j) ≤ m
    | 0, _ => le_of_add_le_left (le_of_add_le_right (room 0 pos))
    | j + 1, hj => le_of_add_le_right (le_of_add_le_right (room j hj))
  rw [eq]
  exact Keeps.behaves (V := fun j past => basisMap fun z => pad m (tape Q blank a j past z))
    { isometry j hj := isIsometry_basisMap (apart a j m (fits j hj))
      start x := by
        refine (congrArg (ket · x) (funext fun i => ?_)).trans (ket_apply ..)
        by_cases hi : i.val < width (Q a) + 1 <;> simp [tape, writeFrom, trail, pad, hi, ← List.replicate_succ']
      call j hj past := (congrArg (· * _) (ite_eq_left hj)).trans
        (((calls a j).2 f m (le_of_add_le_left (room j hj))).2 past) }

/-- So the circuits behave exactly like any oracle `T` that has the same Kraus operators. -/
theorem exists_universalSimulator_keeps : ∃ S, UniversalSimulator.Efficient Q X Y S queries ∧
    ∀ a q f T V, Keeps (K a f) (blank a) T q V → Same ((S a).withOracle q f) T q := by
  obtain ⟨S, hS, behaves⟩ := exists_universalSimulator_behaves layout hM hG hblank efficient keeps
  exact ⟨S, hS, fun a q f T V kept R _ _ O D few => (behaves a q f R O D few).trans (kept.behaves R O D few).symm⟩

end Exact

/-! ## Calls that need new registers -/

omit layout hM hG hblank

section Branch
variable {Z Z' A B J : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [Fintype A] [DecidableEq A] [Fintype B]
  [Fintype J] {U : Matrix (Z' × B) (Z × A) ℂ}

variable (U) in
/-- The call `U` with its new registers in the state `φ`, for one value of the junk. -/
def Growth.branch (φ : Ket A) (g : B) : Matrix Z' Z ℂ := of fun y x => ∑ n, U (y, g) (x, n) * φ n

theorem Growth.sum_normSq_branch (h : IsIsometry U) (φ : Ket A) (v : Ket Z) :
    ∑ g, normSq (Growth.branch U φ g *ᵥ v) = normSq φ * normSq v := by
  rw [mul_comm, ← normSq_tensor, ← h.normSq_mulVec, normSq, Fintype.sum_prod_type_right]
  simp only [normSq, Growth.branch, mulVec, dotProduct, Fintype.sum_prod_type, of_apply, Finset.sum_mul, tensor_apply,
    mul_assoc, mul_comm (v _)]

/-- The same if the new registers come with junk of their own. -/
theorem Growth.sum_normSq_branch_junk (h : IsIsometry U) (φ : Ket (A × J)) (v : Ket Z) :
    ∑ g : B × J, normSq (Growth.branch U (fun n => φ (n, g.2)) g.1 *ᵥ v) = normSq φ * normSq v := by
  simp only [Fintype.sum_prod_type_right, sum_normSq_branch h, ← Finset.sum_mul]
  exact congrArg (· * _) (Fintype.sum_prod_type_right fun z => ‖φ z‖ ^ 2).symm

/-- An error in the state of the new registers is an error of the same size in the Kraus operators. -/
theorem Growth.sum_normSq_branch_sub (h : IsIsometry U) (φ : Ket (A × J)) (ψ : Ket A) (χ : Ket J) (v : Ket Z) :
    ∑ g : B × J, normSq ((Growth.branch U (fun n => φ (n, g.2)) g.1 - χ g.2 • Growth.branch U ψ g.1) *ᵥ v) =
      ‖φ - tensor ψ χ‖₂ ^ 2 * normSq v := by
  rw [norm₂_sq, ← sum_normSq_branch_junk h]
  refine Finset.sum_congr rfl fun g _ => congrArg (fun A => normSq (A *ᵥ v)) (Matrix.ext fun y x => ?_)
  simp [Growth.branch, mul_sub, Finset.sum_mul, mul_comm (χ _), mul_assoc]

end Branch

variable [∀ a j, Coded (N a j)] [∀ a j, Fintype (N a j)] [∀ a j, DecidableEq (N a j)]
include layout hM hG hblank

/-- Call number `j` applies `U a f j` to the caller's register, the memory, and new registers in the state `fresh a j`.
If this is efficient, and `fresh` can be prepared, then some circuits behave almost like any oracle that does so. -/
theorem exists_universalSimulator {fresh : ∀ a j, Ket (N a j)} {k : α → ℕ}
    {U : ∀ a, (X a → Y a) → ∀ j, Matrix ((Q a × M a (j + 1)) × G a j) ((Q a × M a j) × N a j) ℂ}
    (efficient : EfficientOp enc (fun _ f => queryGate f) True (fun (p : α × ℕ) f => U p.1 f p.2) queries)
    (isometry : ∀ a f j, IsIsometry (U a f j))
    (keeps : ∀ a f j y x, U a f j y x ≠ 0 → SameStart (fixed a) (Layout.bits y.1.1) (Layout.bits x.1.1))
    (prepared : Prepared enc (fun (p : α × ℕ) (f : X p.1 → Y p.1) => queryGate f) (fun p => fresh p.1 p.2) (k ·.1))
    (state : ∀ a j, IsState (fresh a j)) :
    ∃ S, UniversalSimulator.Efficient Q X Y S queries ∧
      ∀ a q f T V, Keeps (fun j => Growth.branch (U a f j) (fresh a j)) (blank a) T q V →
        Growth.Close ((S a).withOracle q f) T q (3 * q / 2 ^ k a) := by
  obtain ⟨J, _, _, _, φ, hJ, prepares, close⟩ := prepared
  have hQ := layout.caller.stored.pull (e' := enc) (fun p : α × ℕ => p.1) (show PTime enc Prod.fst by ptime)
  -- A circuit prepares `φ`, applies `U`, and counts the junk of the preparation among its own.
  let K (a f j) (g : G a j × J (a, j)) := Growth.branch (U a f j) (fun n => φ (a, j) (n, g.2)) g.1
  have extend : EfficientOp enc (fun (p : α × ℕ) (f : X p.1 → Y p.1) => queryGate f) True
      (fun p _ => of fun (y : ((Q p.1 × M p.1 p.2) × N p.1 p.2) × J p) x => (1 : Op _) y.1.1 x * φ p (y.1.2, y.2))
      fun _ => 0 :=
    (prepares.one_kronecker (hQ.prod hM)).restrict (i := fun _ x => (x, ()))
      (.of_inverse (fun _ x => x.1) fun _ _ => rfl) (.on_last_two .refl) (hQ.prod hM) (efficient.input.prod hJ)
      (fun _ _ _ _ => rfl) fun _ _ y _ _ => ⟨((y.1, y.2.1), y.2.2), rfl⟩
  have whole := (extend.comp (efficient.kronecker_one hJ)).restrict
    (j := fun p (y : Q p.1 × M p.1 (p.2 + 1) × G p.1 p.2 × J p) => (((y.1, y.2.1), y.2.2.1), y.2.2.2))
    (V := fun p f => of fun y x => K p.1 f p.2 y.2.2 (y.1, y.2.1) x) .refl
    (.of_inverse (fun _ y => (y.1.1.1, y.1.1.2, y.1.2, y.2)) fun _ _ => rfl) (hQ.prod hM)
    (hQ.prod ((hM.pull _ ptree_next_call).prod (hG.prod hJ)))
    (fun p f y x => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp [K, Growth.branch, Matrix.one_apply])
    fun _ _ y _ _ => ⟨(y.1.1.1, y.1.1.2, y.1.2, y.2), rfl⟩
  obtain ⟨S, hS, behaves⟩ := exists_universalSimulator_behaves (G := fun a j => G a j × J (a, j)) (K := K) layout hM
    (hG.prod hJ) hblank whole fun a f j g y x ne =>
      have ⟨n, _, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      keeps a f j (y, g.1) (x, n) (left_ne_zero_of_mul ne)
  refine ⟨S, by simpa only [zero_add] using hS, fun a q f T V kept => ?_⟩
  have near : Near (fun j => Growth.branch (U a f j) (fresh a j)) (K a f) (1 / 2 ^ k a) := fun j => by
    obtain ⟨-, χ, hχ, near⟩ := close (a, j)
    refine ⟨χ, hχ, fun v => (sum_normSq_branch_sub (isometry a f j) ..).trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm₂_nonneg _) near 2) (normSq_nonneg v)
  have lossless : Lossless fun j => Growth.branch (U a f j) (fresh a j) := fun j v => by
    rw [sum_normSq_branch (isometry a f j), state, one_mul]
  have lossless' : Lossless (K a f) := fun j v => by
    rw [sum_normSq_branch_junk (isometry a f j), (close _).1, one_mul]
  rw [← mul_one_div]
  exact (behaves a q f).close lossless (by positivity) kept.behaves near
    ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) lossless'

end QuantumIdealCipher
