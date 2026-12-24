import OneWayToHiding.Line.Transitions

/-! # Her walk is a walk on a line

The start and the end of block i are the positions 2i and 2i + 1. So the even edges are her blocks, and the odd edges are her
queries and the two ends of the line. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
open scoped Kronecker
variable {a b h n : ℕ} {G : Type} {mirrors : List (Op (Bool × Bool))} {𝓐 : Set (Action a b G)} {M : Op (Bool × Bool)}

/-! ## Four kinds of transition -/

/-- `g` is an involution that has a recipe. -/
def Suits (mirrors : List (Op (Bool × Bool))) (𝓐 : Set (Action a b G)) (g : Transition a b G) : Prop :=
  g ∈ transitions mirrors 𝓐 ∧ ∀ o, Involutive (g o)

theorem allowed_of_suits {g : ℤ → Transition a b G} (H : ∀ e, Suits mirrors 𝓐 (g e)) :
    Allowed (transitions mirrors 𝓐) fun o e => g e o := fun e => ⟨.inr (H e).1, (H e).2⟩

/-- Act on the two qubits of the walk. -/
def turning (M : Op (Bool × Bool)) : Transition a b G := fun _ p => (onQubits M p.1, onQubits M p.2)

/-- Act on the shared qubits, in one way if the state is inactive and in another if it is active. -/
def acting (U : Bool → Action a b G) : Transition a b G := fun o p => (fun w => U w.1 o (p.1 w), fun w => U w.1 o (p.2 w))

/-- An active state crosses the edge, by `U` forwards and by `U'` backwards. -/
def crossing (U U' : Action a b G) : Transition a b G := fun o p =>
  (fun w => if w.1 then p.1 w else U' o (p.2 w), fun w => if w.1 then p.2 w else U o (p.1 w))

open Classical in
def beside (M : Op (Bool × Bool)) (j : Junction a b G) (o : Oracles a b) (here across : Site G) : Site G := fun w z =>
  if Junction.Crucial o.S j z then (M *ᵥ (here · z)) w else if w.1 then -here w z else across w (Junction.apply o.O o.side j z)

/-- Cross a query, or meet the mirror `M` there. -/
def querying (M : Op (Bool × Bool)) (j : Junction a b G) : Transition a b G := fun o p =>
  (beside M j o p.1 p.2, beside M j o p.2 p.1)

def ofJunction (j : Junction a b G) : Action a b G := fun o ψ z => ψ (Junction.apply o.O o.side j z)

/-- Change the sign where `minus` holds of the qubit `t`. -/
def sign (t : G) (minus : Bool → Bool) : Action a b G := fun _ ψ z => if minus (z t) then -ψ z else ψ z

theorem suits_turning (mem : M ∈ mirrors) (square : M * M = 1) : Suits mirrors 𝓐 (turning M) := by
  refine ⟨⟨{ qubits := fun _ => M }, fun _ => .tail _ mem, fun _ _ _ => .inl rfl, fun o Φ => ?_⟩, fun o p => ?_⟩ <;>
    refine Prod.ext ?_ ?_ <;> funext w z <;> simp [Recipe.apply, afterTest, idle, turning, onQubits_apply, square]

theorem suits_acting {U : Bool → Action a b G} (mem : ∀ i, U i ∈ insert idle 𝓐) (twice : ∀ i o ψ, U i o (U i o ψ) = ψ) :
    Suits mirrors 𝓐 (acting U) := by
  refine ⟨⟨{ shared := fun _ _ => U }, fun _ => .head _, fun _ _ => mem, fun o Φ => ?_⟩, fun o p => by simp [acting, twice]⟩
  simp [Recipe.apply, afterTest_none, acting]

theorem suits_crossing {U U' : Action a b G} (mem : U ∈ 𝓐) (mem' : U' ∈ 𝓐) (back : ∀ o ψ, U' o (U o ψ) = ψ)
    (forth : ∀ o ψ, U o (U' o ψ) = ψ) : Suits mirrors 𝓐 (crossing U U') := by
  refine ⟨⟨{ moves := fun _ inactive => !inactive,
             shared := fun _ right inactive => if inactive then idle else if right then U else U' },
    fun _ => .head _, by rintro _ (_ | _) (_ | _) <;> simp [mem, mem'], fun o Φ => ?_⟩, fun o p => ?_⟩
  · refine Prod.ext ?_ ?_ <;> funext ⟨inactive, flag⟩ <;> cases inactive <;> simp [Recipe.apply, afterTest_none, crossing, idle]
  · refine Prod.ext ?_ ?_ <;> funext ⟨inactive, flag⟩ <;> cases inactive <;> simp [crossing, back, forth]

theorem suits_querying {j : Junction a b G} {t : G} (mem : M ∈ mirrors) (square : M * M = 1) (query : ofJunction j ∈ insert idle 𝓐)
    (negate : sign t (fun _ => true) ∈ 𝓐) : Suits mirrors 𝓐 (querying M j) := by
  let R : Recipe a b G := ⟨j, fun χ => if χ then M else 1, fun χ inactive => !χ && !inactive,
    fun χ _ inactive => if χ then idle else if inactive then sign t fun _ => true else ofJunction j⟩
  have gives (o Φ right) : R.apply o Φ false right = beside M j o (Φ false right) (Φ false !right) := by
    funext ⟨inactive, flag⟩ z
    by_cases crucial : Junction.Crucial o.S j z <;> cases inactive <;>
      simp [R, Recipe.apply, afterTest, beside, crucial, idle, sign, ofJunction, onQubits_apply, Junction.crucial_apply]
  have twice (o here across) : beside M j o (beside M j o here across) (beside M j o across here) = here := by
    funext ⟨inactive, flag⟩ z
    by_cases crucial : Junction.Crucial o.S j z <;> cases inactive <;>
      simp [beside, crucial, square, Junction.crucial_apply, Junction.apply_involutive o.O o.side j z]
  exact ⟨⟨R, by rintro (_ | _) <;> simp [R, mem], by rintro (_ | _) _ (_ | _); exacts [query, .inr negate, .inl rfl, .inl rfl],
    fun o Φ => Prod.ext (gives ..) (gives ..)⟩, fun o p => Prod.ext (twice ..) (twice ..)⟩

/-! ## What is done to her qubits -/

variable [Fintype G] [DecidableEq G]

def ofCircuit (C : Circuit a b G) : Action a b G := fun o ψ => C.op o.O o.side *ᵥ ψ

omit [Fintype G] [DecidableEq G] in
theorem optional_sign (t : G) (minus : Bool → Bool) : Optional h {(sign t minus : Action a b G)} 2 := by
  refine (optional_gate (G := Unit) (by simp) (isUnitary_diagonal (d := fun v => if minus (v ()) then -1 else 1)
    fun v => by split_ifs <;> simp)).anywhere.mono ?_ le_rfl
  rintro _ rfl
  refine ⟨.punit t, ?_⟩
  funext o ψ z
  simp only [placed, ofMatrix, mulVec_diagonal, overwrite_self]
  simp [sign]; rfl

/-- One gate and its inverse, on any qubits. -/
def copiesOf (g : QGate) : Set (Action a b G) :=
  {U | IsUnitary g.matrix ∧ ((∃ w, placed w (ofMatrix g.matrix) = U) ∨ ∃ w, placed w (ofMatrix g.matrixᴴ) = U)}

omit [DecidableEq G] in
theorem optional_copiesOf {g : QGate} (simple : g.arity ≤ 2 ∨ g = .toffoli) : Optional h (copiesOf g : Set (Action a b G)) 9 := by
  by_cases unitary : IsUnitary g.matrix
  swap; exact cheap_idle fun _ hU => hU.resolve_right fun hU => unitary hU.1
  suffices both : Optional h {(ofMatrix g.matrix : Action a b _)} 8 ∧ Optional h {(ofMatrix g.matrixᴴ : Action a b _)} 8 from
    (both.1.anywhere.union both.2.anywhere).mono (fun _ hU => hU.2) le_rfl
  rcases simple with few | rfl
  · exact ⟨(optional_gate (by simpa) unitary).mono subset_rfl (by decide),
      (optional_gate (by simpa) (IsIsometry.conjTranspose unitary)).mono subset_rfl (by decide)⟩
  have twice : Involutive fun x : Fin 3 → Bool => ![x 0, x 1, xor (x 2) (x 0 && x 1)] := fun x => by
    funext i; fin_cases i <;> simp
  rw [show QGate.toffoli.matrixᴴ = QGate.toffoli.matrix from conjTranspose_basisMap_of_involutive twice, and_self]
  refine (cheap_permute (G := Fin 3) (k := 3) (by simp)).mono ?_ (by simp) le_rfl
  rintro _ (rfl | rfl)
  exacts [⟨1, rfl⟩, ⟨twice.toPerm, by funext o ψ; exact (basisMap_mulVec_of_involutive twice ψ).symm⟩]

/-- Her blocks and their inverses. -/
def blocksOf (u : ℝ) (h : ℕ) : Set (Action a b G) :=
  {U | ∃ C : Circuit a b G, C.length ≤ h ∧ (∀ o ∈ C, ∃ g, o = .gate g ∧ g.gate ∈ reflectionGates u) ∧
    (U = ofCircuit C ∨ U = ofCircuit C.inv)}

theorem optional_blocksOf (u : ℝ) {k : ℕ} (hk : h ≤ 2 ^ k) : Optional h (blocksOf u h : Set (Action a b G)) (14 + k) := by
  obtain ⟨l, length, simple, all⟩ : ∃ l : List QGate, l.length = 5 ∧ (∀ g ∈ l, g.arity ≤ 2 ∨ g = .toffoli) ∧
      ∀ g ∈ reflectionGates u, g ∈ l :=
    ⟨[.not, .cnot, .toffoli, ⟨1, _⟩, ⟨2, _⟩], rfl, by simp, fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hg⟩
  have gates := optional_unionList (h := h) l fun g hg => optional_copiesOf (a := a) (b := b) (G := G) (simple g hg)
  let one (o : Operation a b G) : Action a b G := fun e ψ => o.op e.O e.side *ᵥ ψ
  have product (C : Circuit a b G) : (C.map one).foldr (· ⨾ ·) idle = ofCircuit C := by
    induction C with
    | nil => funext o ψ; exact (one_mulVec ψ).symm
    | cons o C ih => rw [List.map_cons, List.foldr_cons, ih]; funext e ψ; exact mulVec_mulVec ..
  have gate (g : PlacedGate (gatesOn 3) G) : placed g.wires (ofMatrix g.gate.matrix) = one (.gate g) := by
    funext e ψ y; exact (onWires_mulVec ..).symm
  refine (gates.lists k).mono ?_ (by omega) le_rfl
  rintro _ (rfl | ⟨C, short, hers, rfl | rfl⟩)
  · exact ⟨[], by simp, by simp, rfl⟩
  · refine ⟨_, by simpa using short.trans hk, List.forall_mem_map.2 fun o ho => ?_, product C⟩
    obtain ⟨g, rfl, mem⟩ := hers o ho
    exact ⟨_, all _ mem, g.mem.2, .inl ⟨_, gate g⟩⟩
  · refine ⟨C.inv.map one, by simpa [Circuit.inv] using short.trans hk, List.forall_mem_map.2 fun _ inverse => ?_, product C.inv⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 inverse)
    obtain ⟨g, rfl, mem⟩ := hers o ho
    exact ⟨_, all _ mem, g.mem.2, .inr ⟨g.wires, by funext e ψ y; exact (onWires_mulVec ..).symm⟩⟩

/-! ## The line -/

variable {A : Attacker a b}

/-- Her blocks, her queries, and the changes of sign. -/
def repertoire (A : Attacker a b) (u : ℝ) (h : ℕ) : Set (Action a b A.Qubit) :=
  blocksOf u h ∪ (((Set.range (call · Oracles.O) ∪ Set.range (call · Oracles.side))) ∪
    ({sign A.output fun _ => true} ∪ {sign A.output id}))

theorem optional_repertoire (A : Attacker a b) (u : ℝ) {k : ℕ} (width : a + b ≤ h) (hk : h ≤ 2 ^ k) :
    Optional h (repertoire A u h) (14 + k + 1) :=
  have calls := (optional_call (G := A.Qubit) (hasCircuit_query _) (by simpa using width.trans hk) hk).union
    (optional_call (hasCircuit_sideQuery (a := a) (b := b) _) (by simpa using width.trans hk) hk)
  have signs := (optional_sign (a := a) (b := b) (h := h) A.output fun _ => true).union (optional_sign A.output id)
  (optional_blocksOf u hk).union
    (((calls.mono (m' := k + 3) subset_rfl (by omega)).union (signs.mono subset_rfl (by omega))).mono subset_rfl (by omega))

/-- The reflection that releases a slice of her state. -/
def release (n : ℕ) : Op (Bool × Bool) := lingeringMirror √(2 * n + 1)

def edge (B : Blocks A h n) (M : Op (Bool × Bool)) (e : ℤ) : Transition a b A.Qubit :=
  if e < 0 then turning (release n)
  else if e % 2 = 0 then crossing (ofCircuit (B.block (e / 2).toNat)) (ofCircuit (B.block (e / 2).toNat).inv)
  else if (e / 2).toNat + 1 < n then querying M (B.query (e / 2).toNat)
  else acting fun inactive => sign A.output (inactive || ·)

theorem lingeringMirror_mul_self (u : ℝ) : lingeringMirror u * lingeringMirror u = 1 := by
  rw [lingeringMirror, ← mul_kronecker_mul, reflection_mul_self, one_mul, one_kronecker_one]

theorem suits_edge (B : Blocks A h n) {u : ℝ} (hers : ∀ i, ∀ o ∈ B.block i, ∃ g, o = .gate g ∧ g.gate ∈ reflectionGates u)
    (square : M * M = 1) (e : ℤ) : Suits [M, release n] (repertoire A u h) (edge B M e) := by
  unfold edge
  split_ifs
  · exact suits_turning (by simp) (lingeringMirror_mul_self _)
  · refine suits_crossing (.inl ⟨_, B.length_le _, hers _, .inl rfl⟩) (.inl ⟨_, B.length_le _, hers _, .inr rfl⟩) ?_ ?_ <;>
      intro o ψ <;> simp only [ofCircuit, Circuit.op_inv, mulVec_mulVec, one_mulVec,
        IsIsometry.conjTranspose_mul (Circuit.isUnitary_op o.O o.side (B.block (e / 2).toNat)),
        IsIsometry.mul_conjTranspose (Circuit.isUnitary_op o.O o.side (B.block (e / 2).toNat))]
  · refine suits_querying (t := A.output) (.head _) square ?_ (.inr (.inr (.inl rfl)))
    rcases B.query (e / 2).toNat with _ | ⟨_ | _, w⟩
    exacts [.inl rfl, .inr (.inr (.inl (.inl ⟨w, rfl⟩))), .inr (.inr (.inl (.inr ⟨w, rfl⟩)))]
  · refine suits_acting ?_ fun i o ψ => funext fun z => by simp only [sign]; split_ifs <;> simp
    rintro (_ | _)
    exacts [.inr (.inr (.inr (.inr rfl))), .inr (.inr (.inr (.inl rfl)))]

/-- The positions of the clock, and one more at each end. -/
def span (n : ℕ) : Set ℤ := {x | -1 ≤ x ∧ x ≤ 2 * n}

/-- The same state, by positions and by values of the clock. -/
def Matches (n : ℕ) (Φ : ℤ → Site G) (Ψ : WalkState (G → Bool)) : Prop :=
  ∀ i < n, Φ (2 * (i : ℕ)) = Ψ (.startOf i) ∧ Φ (2 * (i : ℕ) + 1) = Ψ (.endOf i)

theorem matches_walk (B : Blocks A h n) (M : Op (Bool × Bool)) (s : Setting A) {Φ : ℤ → Site A.Qubit}
    (start : Matches n Φ ((B.setting s).walk n M 0)) (t : ℕ) :
    Matches n (run (within (span n) (edge B M · ⟨s.O, s.side, s.S⟩)) true t Φ) ((B.setting s).walk n M t) := by
  set o : Oracles a b := ⟨s.O, s.side, s.S⟩
  have inside {e : ℤ} (lo : -1 ≤ e) (hi : e < 2 * n) : within (span n) (edge B M · o) e = edge B M e o :=
    ite_eq_left ⟨⟨lo, by omega⟩, by omega, by omega⟩
  generalize within (span n) (edge B M · o) = W at inside
  have atQuery (i here across) :
      beside M (B.query i) o here across = (B.setting s).atQuery M i ((B.setting s).O i) here across := by
    classical
    funext w z
    by_cases crucial : Junction.Crucial s.S (B.query i) z <;> cases inactive : w.1 <;>
      simp [beside, BlockSetting.atQuery, Blocks.setting, o, crucial, inactive, sub_mulVec, proj_mulVec, onQubits_apply,
        basisMap_mulVec_of_involutive (Junction.apply_involutive s.O s.side (B.query i))]
  have queries {Φ Ψ} (H : Matches n Φ Ψ) : Matches n (half W true Φ) ((B.setting s).crossQueries n M Ψ) := fun i hi => by
    constructor
    · rcases i with _ | i
      · rw [show 2 * ((0 : ℕ) : ℤ) = -1 + 1 from rfl, half_right (by decide), inside le_rfl (by omega), edge, ite_eq_left (by decide)]
        exact congrArg (onQubits (release n)) (H 0 hi).1
      · have next : 2 * ((i + 1 : ℕ) : ℤ) = 2 * i + 1 + 1 := by omega
        rw [next, half_right (by simp), inside (by omega) (by omega), edge, ite_eq_right (by omega), ite_eq_right (by omega),
          show ((2 * (i : ℤ) + 1) / 2).toNat = i by omega, ite_eq_left hi, ← next, (H _ hi).1, (H i (by omega)).2]
        exact atQuery ..
    · rw [half_left (by simp), inside (by omega) (by omega), edge, ite_eq_right (by omega), ite_eq_right (by omega),
        show ((2 * (i : ℤ) + 1) / 2).toNat = i by omega, (H i hi).2, BlockSetting.crossQueries]
      split_ifs with more
      · rw [show 2 * (i : ℤ) + 1 + 1 = 2 * ((i + 1 : ℕ) : ℤ) by omega, (H _ more).1,
          show ((B.setting s).O i)ᴴ = (B.setting s).O i from
            conjTranspose_basisMap_of_involutive (Junction.apply_involutive _ _ _)]
        exact atQuery ..
      · classical
        funext w z
        cases inactive : w.1 <;> cases accepts : z A.output <;>
          simp [acting, sign, inactive, accepts, Blocks.setting, sub_mulVec, two_nsmul, add_mulVec, proj_mulVec, -nsmul_eq_mul]
  have blocks {Φ Ψ} (H : Matches n Φ Ψ) : Matches n (half W false Φ) ((B.setting s).crossBlocks Ψ) := fun i hi => by
    rw [half_right (by simp), half_left (by simp), inside (by omega) (by omega), edge, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * (i : ℤ) / 2).toNat = i by omega, (H i hi).1, (H i hi).2]
    simp only [crossing, ofCircuit, Circuit.op_inv]
    constructor <;> funext ⟨inactive, flag⟩ <;> cases inactive <;> rfl
  induction t with
  | zero => exact start
  | succ t ih => rw [run, iterate_succ_apply']; exact blocks (queries ih)

end OneWayToHiding.Line
