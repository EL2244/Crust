import Shared.Complexity.Boolean.Classes
import Shared.Complexity.Boolean.Khrapchenko
import Shared.Sanity.CircuitEncodings

/-!
# Tests of Boolean circuits and formulas

These theorems test the size, depth and wires of `Circuit`, the kinds of gates in `GateSet`, and `DeMorganFormula`. Parity of `n`
bits has its known costs: exactly `n - 1` gates and depth ⌈log₂ n⌉ over the binary basis, and at least `n²` leaves.
-/

noncomputable section

namespace Complexity.Sanity.CircuitSize

open Cryptography Filter Finset CircuitEncodings

variable {ι κ : Type}

/-! ## Parity -/

/-- Changing one bit changes the parity. -/
theorem parityOf_flip [Fintype ι] [DecidableEq ι] (x : ι → Bool) (i : ι) :
    parityOf (Function.update x i (!x i)) = !parityOf x := by
  have key (y : ι → Bool) (hy : y i = false) : parityOf (Function.update y i true) = !parityOf y := by
    have : (univ.filter fun j => Function.update y i true j = true) = insert i (univ.filter fun j => y j = true) := by
      ext j
      by_cases e : j = i <;> simp [e]
    rw [parityOf, this, card_insert_of_notMem (by simp [hy]), parityOf]
    simp only [Nat.odd_add_one, decide_not]
  cases h : x i
  · exact key x h
  · have := key (Function.update x i false) (by simp)
    rw [Function.update_idem, ← h, Function.update_eq_self] at this
    simp [this, h]

/-- No proper subset of the bits of an input settles its parity. -/
theorem card_le_of_settles_parity [Fintype ι] {S : Finset ι} {x : ι → Bool}
    (h : ∀ y, (∀ i ∈ S, y i = x i) → parityOf y = parityOf x) : Fintype.card ι ≤ S.card := by
  classical
  refine card_le_card fun i _ => by_contra fun hi => ?_
  have := h (Function.update x i (!x i)) fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
  simp [parityOf_flip] at this

/-! ## Size -/

/-- A function with a circuit of `s` gates of two arguments depends on at most `s + 1` variables. -/
theorem inSize_dependsOn [Finite ι] {f : (ι → Bool) → Bool} {s : ℕ} (h : InSize .binary f s) :
    ∃ S : Finset ι, S.card ≤ s + 1 ∧ ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y := by
  classical
  obtain ⟨T, small, eq⟩ := reads_few_bits (h.hasCirc.with (G := noGates))
  refine ⟨T.image Sigma.fst, card_image_le.trans (by simpa [add_comm] using small), fun x y e => ?_⟩
  refine Faithful.inj (eq x y fun p hp => ?_)
  exact congrArg (bit p.2) (e p.1 (mem_image_of_mem _ hp))

/-- **Parity of `n` bits takes exactly `n - 1` gates** over the full binary basis. -/
theorem inSize_parity_iff [Fintype ι] {s : ℕ} : InSize .binary (parityOf (ι := ι)) s ↔ Fintype.card ι ≤ s + 1 := by
  classical
  constructor
  · intro h
    obtain ⟨S, small, eq⟩ := inSize_dependsOn h
    exact (card_le_of_settles_parity (x := fun _ => false) fun y e => eq _ _ e).trans small
  · intro h
    have key (S : Finset ι) : InSize .binary (fun x : ι → Bool => decide (Odd (S.filter fun i => x i = true).card)) (S.card - 1) := by
      induction S using Finset.induction_on with
      | empty => exact (InSize.const false).congr (by simp)
      | insert i S new ih =>
        have step (x : ι → Bool) : decide (Odd ((insert i S).filter fun i => x i = true).card) =
            (x i ^^ decide (Odd (S.filter fun i => x i = true).card)) := by
          rw [filter_insert]
          cases e : x i
          · simp
          · rw [ite_eq_left rfl, card_insert_of_notMem (by simp [new])]
            simp only [Nat.odd_add_one, decide_not, Bool.true_xor]
        rcases S.eq_empty_or_nonempty with rfl | ne
        · exact (InSize.input i).congr fun x => by rw [step]; simp
        · have := ne.card_pos
          exact ((InSize.op (· ^^ ·) (.input (s := 0) i) ih).mono (by rw [card_insert_of_notMem new]; omega)).congr step
    exact (key univ).mono (by rw [card_univ]; omega)

/-- Without gates, a circuit gives an input or a constant. -/
theorem inSize_zero_iff {B : Complexity.GateSet} {f : (ι → Bool) → Bool} :
    InSize B f 0 ↔ (∃ i, f = fun x => x i) ∨ ∃ b, f = fun _ => b := by
  constructor
  · intro h
    refine (h.depth.induction (P := fun d f => d = 0 → (∃ i, f = fun x => x i) ∨ ∃ b, f = fun _ => b)
      (fun _ i _ => .inl ⟨i, rfl⟩) (fun _ b _ => .inr ⟨b, rfl⟩) (fun _ _ _ _ _ e => nomatch e)) rfl
  · rintro (⟨i, rfl⟩ | ⟨b, rfl⟩)
    exacts [.input i, .const b]

/-- The negation of an input costs a gate, also where negations at gates are free. -/
theorem negation_costs_a_gate {B : Complexity.GateSet} (i : ι) : ¬InSize B (fun x => !x i) 0 := by
  rw [inSize_zero_iff]
  rintro (⟨j, e⟩ | ⟨b, e⟩)
  · simpa using congrFun e fun _ => true
  · simpa using (congrFun e fun _ => true).trans (congrFun e fun _ => false).symm

/-- A gate may feed several outputs and is counted once. -/
theorem shared_gate_counts_once {B : Complexity.GateSet} {f : (ι → Bool) → Bool} {s : ℕ} (h : InSize B f s) :
    MapInSize B (fun x (_ : κ) => f x) s := MapInSize.reindex h fun _ => ()

/-! ## Depth and wires -/

/-- `Chain C j m`: there are `m` gates, of which each reads the one before it and the last is `j`. -/
inductive Chain (C : Circuit ι κ) : Fin C.size → ℕ → Prop
  | single (j) : Chain C j 1
  | step {i j m} (a) : Chain C i m → C.arg j a = .gate i → Chain C j (m + 1)

/-- **Depth is the number of gates on a longest path.** -/
theorem depthAtMost_iff_chain (C : Circuit ι κ) (d : ℕ) : C.DepthAtMost d ↔ ∀ j m, Chain C j m → m ≤ d := by
  rw [Circuit.depthAtMost_iff]
  constructor
  · rintro ⟨level, lt, up⟩ j m h
    suffices m ≤ level j + 1 from this.trans (lt j)
    induction h with
    | single => omega
    | step a _ e ih => have := up _ a _ e; omega
  · intro h
    have bdd (j) : BddAbove {m | Chain C j m} := ⟨d, h j⟩
    have top (j) : Chain C j (sSup {m | Chain C j m}) := Nat.sSup_mem ⟨1, .single j⟩ (bdd j)
    have pos (j) : 1 ≤ sSup {m | Chain C j m} := le_csSup (bdd j) (.single j)
    refine ⟨fun j => sSup {m | Chain C j m} - 1, fun j => ?_, fun j a i e => ?_⟩
    · have := h j _ (top j)
      have := pos j
      beta_reduce
      omega
    · have : sSup {m | Chain C i m} + 1 ≤ sSup {m | Chain C j m} := le_csSup (bdd j) ((top i).step a e)
      have := pos i
      beta_reduce
      omega

/-- Depth 0 leaves no room for a gate. -/
theorem depthAtMost_zero_iff (C : Circuit ι κ) : C.DepthAtMost 0 ↔ C.size = 0 := by
  refine ⟨fun ⟨level, _⟩ => ?_, fun e => e ▸ C.depthAtMost_size⟩
  by_contra ne
  exact (level ⟨0, Nat.pos_of_ne_zero ne⟩).elim0

/-- A circuit of depth `d` over the binary basis depends on at most `2 ^ d` bits. -/
theorem inDepth_reads_few {d : ℕ} {f : (ι → Bool) → Bool} (h : InDepth f d) :
    ∃ S : Finset ι, #S ≤ 2 ^ d ∧ ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y := by
  classical
  obtain ⟨_, h⟩ := h
  refine h.binary_induction (P := fun d f => ∃ S : Finset ι, #S ≤ 2 ^ d ∧ ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (fun d i => ⟨{i}, Nat.two_pow_pos d, fun x y e => e i (mem_singleton_self i)⟩)
    (fun _ _ => ⟨∅, Nat.zero_le _, fun _ _ _ => rfl⟩) ?_
  rintro d o u v ⟨S, hS, eu⟩ ⟨T, hT, ev⟩
  refine ⟨S ∪ T, (card_union_le S T).trans (by omega), fun x y e => ?_⟩
  beta_reduce
  rw [eu x y fun i hi => e i (mem_union_left _ hi), ev x y fun i hi => e i (mem_union_right _ hi)]

/-- **Parity has depth exactly ⌈log₂ n⌉.** -/
theorem inDepth_parity_iff [Fintype ι] {d : ℕ} : InDepth (parityOf (ι := ι)) d ↔ Fintype.card ι ≤ 2 ^ d := by
  classical
  refine ⟨fun h => ?_, fun le => ?_⟩
  · obtain ⟨S, few, hS⟩ := inDepth_reads_few h
    exact (card_le_of_settles_parity (x := fun _ => false) fun y e => hS _ _ e).trans few
  · have fold (x : ι → Bool) (l : List ι) : l.foldr (fun j v => xor (x j) v) false = decide (Odd (l.countP x)) := by
      induction l with
      | nil => simp
      | cons j l ih => cases e : x j <;> simp [ih, e, Nat.odd_add_one, ← Nat.not_odd_iff_even, -Nat.not_odd_iff_even]
    have := InDepth.foldr xor false (d := 0) (f := fun j (x : ι → Bool) => x j) InDepth.input
      (l := univ.toList) (k := d) (by simpa using le)
    refine (this.mono (by omega)).congr fun x => ?_
    rw [fold, parityOf, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
    simp [List.toFinset_filter]

/-- Whatever its gates, a circuit with one output reads at most one variable more than it has wires. -/
theorem wires_dependsOn (C : Circuit ι Unit) :
    ∃ S : Finset ι, S.card ≤ C.wires + 1 ∧ ∀ x y, (∀ i ∈ S, x i = y i) → C.eval x () = C.eval y () := by
  classical
  let place : Source ι C.size → Option ι | .input i => some i | _ => none
  let used : Finset (Source ι C.size) := insert (C.out ()) ((univ.sigma fun _ => univ).image fun p : Σ j, Fin (C.gate j).arity => C.arg p.1 p.2)
  refine ⟨(used.image place).eraseNone, ?_, fun x y e => ?_⟩
  · refine (card_eraseNone_le _).trans (card_image_le.trans ((card_insert_le _ _).trans (Nat.succ_le_succ ?_)))
    exact card_image_le.trans (by simp [Circuit.wires_eq_sum])
  · have wire (w) (hw : w ∈ used) (h : ∀ i, w = .gate i → C.value x i = C.value y i) : C.wire x w = C.wire y w := by
      rcases w with i | b | j
      exacts [e i (mem_eraseNone.2 (mem_image.2 ⟨_, hw, rfl⟩)), rfl, h j rfl]
    have value (j) : C.value x j = C.value y j := C.gate_induction (P := fun j => C.value x j = C.value y j) (fun j ih => by
      rw [Circuit.value_eq, Circuit.value_eq]
      exact congrArg _ (funext fun a => wire _ (mem_insert_of_mem (mem_image.2 ⟨⟨j, a⟩, by simp, rfl⟩)) (ih a))) j
    rw [Circuit.eval_eq, Circuit.eval_eq]
    exact wire _ (mem_insert_self ..) fun i _ => value i

/-- Parity of `n` bits needs at least `n - 1` wires, whatever the gates, and one arbitrary gate with `n` wires computes any
function. -/
theorem inWires_parity {n s : ℕ} {B : Complexity.GateSet} :
    (InWires B (parityOf (ι := Fin n)) s → n ≤ s + 1) ∧ ∀ f : (Fin n → Bool) → Bool, InWires (fun _ => True) f n := by
  refine ⟨fun ⟨C, _, small, eval⟩ => ?_, fun f => ?_⟩
  · obtain ⟨S, few, eq⟩ := wires_dependsOn C
    have := card_le_of_settles_parity (S := S) (x := fun _ => false) fun y e => by simpa [eval] using eq _ _ e
    rw [Fintype.card_fin] at this
    omega
  · refine ⟨⟨1, fun _ => ⟨n, f⟩, fun _ a => .input a, fun _ => .gate 0, fun _ _ _ e => nomatch e⟩, fun _ => trivial,
      by simp [Circuit.wires], funext fun x => funext fun _ => ?_⟩
    rw [Circuit.eval_eq]
    exact Circuit.value_eq _ x _

/-- Over the binary basis there are at most two wires for each gate. -/
theorem wires_le_of_binary {C : Circuit ι κ} (h : C.Over .binary) : C.wires ≤ 2 * C.size := by
  rw [C.wires_eq_sum]
  exact (sum_le_sum fun j _ => h j).trans (by simp [mul_comm])

/-! ## Formulas -/

/-- **Parity of `n` bits needs `n²` leaves.** (`InFormula.parity` attains this when `n` is a power of two.) -/
theorem formula_parity [Fintype ι] [Nonempty ι] (F : DeMorganFormula ι) (h : F.eval = parityOf) : Fintype.card ι ^ 2 ≤ F.size := by
  classical
  let side (b : Bool) : Finset (ι → Bool) := univ.filter (parityOf · = b)
  have edges (b : Bool) : (side b).card * Fintype.card ι ≤ cubeEdges (side b) (side !b) := by
    refine card_nsmul_le_sum _ _ _ fun a ha => ?_
    rw [← card_filter, ← card_univ]
    refine card_le_card_of_injOn (fun i => Function.update a i (!a i)) (fun i _ => ?_) fun i _ j _ e => ?_
    · refine mem_coe.2 (mem_filter.2 ⟨by simp [side, parityOf_flip, (mem_filter.1 ha).2], i, by simp, fun j hj => ?_⟩)
      by_contra ne
      simp [Function.update_of_ne ne] at hj
    · by_contra ne
      simpa [Function.update_of_ne ne] using congrFun e i
  have pos (b : Bool) : 0 < (side b).card := by
    let x : ι → Bool := fun _ => false
    let i := Classical.arbitrary ι
    by_cases e : parityOf x = b
    · exact card_pos.2 ⟨x, by simp [side, e]⟩
    · exact card_pos.2 ⟨Function.update x i (!x i), mem_filter.2 ⟨mem_univ _, by rw [parityOf_flip]; revert e; cases parityOf x <;> cases b <;> simp⟩⟩
  have bound := F.khrapchenko (A := side true) (B := side false) (by simp [side, h]) (by simp [side, h])
  have both := Nat.mul_le_mul (edges true) ((edges false).trans (cubeEdges_comm _ _).le)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (pos true) (pos false))
  simp only [Bool.not_true, Bool.not_false] at both
  nlinarith

/-- **The XOR of two bits takes exactly four leaves.** -/
theorem formula_xor : (∃ F : DeMorganFormula (Fin 2), F.eval = (fun x => x 0 ^^ x 1) ∧ F.size = 4 ∧ F.depth = 2) ∧
    ∀ F : DeMorganFormula (Fin 2), F.eval = (fun x => x 0 ^^ x 1) → 4 ≤ F.size := by
  refine ⟨⟨.or (.and (.lit 0 true) (.lit 1 false)) (.and (.lit 0 false) (.lit 1 true)), funext fun x => ?_, rfl, rfl⟩,
    fun F h => ?_⟩
  · simp only [DeMorganFormula.eval]
    cases x 0 <;> cases x 1 <;> rfl
  · have bound := F.khrapchenko (A := {![true, false], ![false, true]}) (B := {![false, false], ![true, true]})
      (by simp [h]) (by simp [h])
    have edges : cubeEdges ({![true, false], ![false, true]} : Finset (Fin 2 → Bool)) {![false, false], ![true, true]} = 4 := by
      rw [cubeEdges, sum_pair (by simp), sum_pair (by simp), sum_pair (by simp)]
      simp [ExistsUnique, Fin.exists_fin_two, Fin.forall_fin_two]
    rw [edges, card_pair (by simp), card_pair (by simp)] at bound
    omega

/-- Monotone formulas compute monotone functions only. -/
theorem formula_monotone {F : DeMorganFormula ι} (h : F.IsMonotone) : Monotone F.eval := by
  induction F with
  | const b => exact monotone_const
  | lit i b => obtain rfl : b = true := h; exact fun x y le => by simpa [DeMorganFormula.eval] using le i
  | and F G hF hG => exact (hF h.1).inf (hG h.2)
  | or F G hF hG => exact (hF h.1).sup (hG h.2)

/-! ## The kinds of gates -/

/-- Values of the gates: a tie is not a majority, `mod 3` is 0 on three ones and 1 on two, the empty AND is 1 and the empty OR
is 0. -/
theorem gate_values : (Gate.majority 2).fn ![true, false] = false ∧ (Gate.majority 3).fn ![true, false, true] = true ∧
    (Gate.mod 3 3).fn ![true, true, true] = false ∧ (Gate.mod 3 3).fn ![true, false, true] = true ∧
    (Gate.mod 2 2).fn ![true, true] = false ∧ (Gate.and 0).fn ![] = true ∧ (Gate.or 0).fn ![] = false ∧
    (Gate.threshold ![2, -1] 1).fn ![true, true] = true ∧ (Gate.threshold ![2, -1] 1).fn ![false, true] = false := by
  decide

/-- Monotone circuits compute monotone functions only. -/
theorem monotone_of_inSize {f : (ι → Bool) → Bool} {s : ℕ} (h : InSize .monotone f s) : Monotone f := by
  refine h.depth.induction (P := fun _ f => Monotone f) (fun _ i _ _ le => le i) (fun _ _ => monotone_const) ?_
  rintro _ _ u (rfl | rfl) ih x y le <;> rw [Bool.le_iff_imp] <;> simp only [Gate.and, Gate.or, decide_eq_true_eq]
  exacts [fun all i => Bool.le_iff_imp.1 (ih i le) (all i), fun ⟨i, hi⟩ => ⟨i, Bool.le_iff_imp.1 (ih i le) hi⟩]

/-- XOR is a binary gate and a gate of AC⁰[2], but not a threshold gate, a gate of AC⁰, a De Morgan gate or a majority. -/
theorem xor_gate : let xor : Gate := ⟨2, fun x => x 0 ^^ x 1⟩
    GateSet.binary xor ∧ GateSet.andOrMod 2 xor ∧ ¬GateSet.threshold xor ∧ ¬GateSet.andOr xor ∧ ¬GateSet.deMorgan xor ∧
      ∀ m, ¬GateSet.majority m xor := by
  have andOr : ¬GateSet.andOr ⟨2, fun x => x 0 ^^ x 1⟩ := by
    rw [GateSet.andOr_iff]
    decide
  refine ⟨le_refl 2, GateSet.andOrMod_iff.2 (.inr ⟨fun _ => true, true, by decide⟩), fun h => ?_, andOr,
    fun h => andOr h.andOr, fun m h => ?_⟩
  · obtain ⟨w, θ, h⟩ := GateSet.threshold_iff.1 h
    have a := h ![false, false]
    have b := h ![true, false]
    have c := h ![false, true]
    have d := h ![true, true]
    simp [Fin.sum_univ_two] at a b c d
    omega
  · exact absurd (GateSet.majority_iff.1 h).2 (by decide)

/-- Over the De Morgan basis a negated input takes one gate, an AND that reads it twice. -/
theorem inSize_deMorgan_not (i : ι) : InSizeDepth .deMorgan (fun x => !x i) 1 1 :=
  ((InSizeDepth.gate (g := (Gate.and 2).negate (fun _ => false) true) ⟨_, rfl, _, _, rfl⟩).rename fun _ => i).congr
    fun x => by cases e : x i <;> simp [Gate.negate, Gate.and, e]

/-- **The De Morgan basis is `U₂`:** one gate computes every function of two bits but XOR and its negation. -/
theorem deMorgan_one_gate_iff (op : Bool → Bool → Bool) :
    InSizeDepth .deMorgan (fun x : Fin 2 → Bool => op (x 0) (x 1)) 1 1 ↔ op ≠ xor ∧ op ≠ fun u v => !(u ^^ v) := by
  have hard : ¬InFormula (fun x : Fin 2 → Bool => x 0 ^^ x 1) (2 ^ 1) 1 := fun ⟨F, small, _, e⟩ => by
    have := formula_xor.2 F e
    omega
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro rfl
    exact hard h.inFormula_deMorgan
  · rintro rfl
    exact hard (h.inFormula_deMorgan.not.congr (by simp))
  · have all : ∀ op : Bool → Bool → Bool, (op ≠ xor ∧ op ≠ fun u v => !(u ^^ v)) →
        ∃ (s : Fin 2 → Bool) (t : Bool) (w : Fin 2 → Fin 2 ⊕ Bool), ∀ x : Fin 2 → Bool,
          op (x 0) (x 1) = ((Gate.and 2).negate s t).fn fun i => (w i).elim x id := by decide +kernel
    obtain ⟨s, t, w, e⟩ := all op h
    exact ((InSizeDepth.gate (g := (Gate.and 2).negate s t) ⟨_, rfl, _, _, rfl⟩).subst w).congr e

/-- Over the De Morgan basis, XOR takes more than one gate and at most three. -/
theorem deMorgan_xor : InSize .deMorgan (parityOf (ι := Fin 2)) 3 ∧ ¬InSize .deMorgan (parityOf (ι := Fin 2)) 1 := by
  constructor
  · have and (s : Fin 2 → Bool) (t : Bool) : InSize .deMorgan ((Gate.and 2).negate s t).fn 1 :=
      (InSizeDepth.gate (B := .deMorgan) ⟨_, rfl, s, t, rfl⟩).size
    have both := MapInSize.pi (B := .deMorgan) (s := 1)
      (F := fun (x : Fin 2 → Bool) (k : Fin 2) => ((Gate.and 2).negate (fun _ => k = 0) true).fn x)
      fun k => and (fun _ => k = 0) true
    exact ((and (fun _ => false) false).comp both).congr (by decide)
  · intro h
    obtain ⟨F, small, -, eval⟩ := h.depth.inFormula_deMorgan
    have := (formula_parity F eval).trans small
    simp at this

/-- **XOR is not a threshold function, but two threshold gates compute it.** -/
theorem xor_threshold : (∀ s, ¬InSizeDepth .threshold (fun x : Fin 2 → Bool => x 0 ^^ x 1) s 1) ∧
    InSizeDepth .threshold (fun x : Fin 2 → Bool => x 0 ^^ x 1) 2 2 := by
  constructor
  · intro s h
    let Flat (u : (Fin 2 → Bool) → Bool) : Prop := ∀ w : ℤ,
      (if u ![false, false] then w else 0) + (if u ![true, true] then w else 0) =
        (if u ![false, true] then w else 0) + if u ![true, false] then w else 0
    let NotXor (u : (Fin 2 → Bool) → Bool) : Prop :=
      ¬(u ![false, false] = false ∧ u ![true, true] = false ∧ u ![false, true] = true ∧ u ![true, false] = true)
    have := h.induction (P := fun d u => (d = 0 → Flat u) ∧ (d ≤ 1 → NotXor u))
      (fun _ i => by fin_cases i <;> simp [Flat, NotXor]) (fun _ b => by cases b <;> simp [Flat, NotXor]) ?_
    · exact this.2 le_rfl (by simp)
    intro d g u hg hu
    refine ⟨nofun, fun le ⟨a, b, c, e⟩ => ?_⟩
    obtain ⟨w, θ, hw⟩ := GateSet.threshold_iff.1 hg
    have := sum_congr rfl fun j (_ : j ∈ univ) => (hu j).1 (by omega) (w j)
    simp only [hw, decide_eq_false_iff_not, decide_eq_true_eq, sum_add_distrib] at a b c e this
    omega
  · have first : InSizeDepth .threshold (fun x : Fin 2 → Bool => x 0 && x 1) 1 1 :=
      (inSizeDepth_threshold (fun _ => 1) 2).congr fun x => by
        rw [Fin.sum_univ_two]
        cases x 0 <;> cases x 1 <;> norm_num
    have both := (MapInSizeDepth.wiring (B := .threshold) (s := 0) (d := 1) (ι := Fin 2) Sum.inl).sumElim first
    exact ((inSizeDepth_threshold (Sum.elim (fun _ => 1) fun _ : Unit => -2) 1).comp both).congr fun x => by
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [Fin.sum_univ_two, h0, h1] <;> norm_num

/-- The bottom gates count toward the depth: a DNF has depth 2, and so every function of `n` bits has a circuit of
`2 ^ n + 1` unbounded AND and OR gates of that depth. -/
theorem inSizeDepth_andOr_two [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    InSizeDepth .andOr f (2 ^ Fintype.card ι + 1) 2 := by
  have terms := InSizeDepth.any (B := .andOr) (F := fun x (z : {z // f z = true}) => false ^^ decide (∀ k, x k = z.1 k))
    fun z => inSizeDepth_forall z.1 false
  refine (terms.mono ?_ le_rfl).congr fun x => ?_
  · simpa using Fintype.card_subtype_le fun z => f z = true
  · rw [Bool.eq_iff_iff]
    simp [← funext_iff]

/-- One oracle gate of fan-in `n` answers the oracle's question about the input, at size 1 and depth 1. With fan-in at most
two, the oracle adds nothing. -/
theorem oracle_gate (O : List Bool → Bool) (n : ℕ) :
    InSizeDepth (.oracle O n) (fun x : Fin n → Bool => O (List.ofFn x)) 1 1 ∧ (n ≤ 2 → GateSet.oracle O n = .binary) :=
  ⟨InSizeDepth.gate (g := ⟨n, fun x => O (List.ofFn x)⟩) (.inr ⟨le_rfl, fun _ => rfl⟩),
    fun le => funext fun _ => propext ⟨fun h => h.elim id fun h => h.1.trans le, .inl⟩⟩

end Complexity.Sanity.CircuitSize
