import ConstantDepthEncryption.Background.Circuits
import ConstantDepthEncryption.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# Theorem 1.1 with the paper's way of counting

In the shared library's circuits, negations and constants are free. In Section 5 of the paper, a negation is a gate that counts
toward the size but not toward the depth, and a constant is an AND or an OR of no inputs. Here we write down those conventions,
and check that our form of Theorem 1.1 implies the printed one.
-/

noncomputable section

namespace ConstantDepthEncryption.AsPrinted

open Complexity Cryptography Filter Real

variable {ι κ X Y : Type} [Bits X] [Bits Y] {s d : ℕ}

/-! ## The conventions of Section 5 -/

/-- Negation, as a gate of its own. -/
def notGate : Gate := ⟨1, fun x => !x 0⟩

/-- The gates of the users: NOT, and AND and OR of any number of inputs. -/
def andOrNot : GateSet := fun g => g = notGate ∨ ∃ k, g = .and k ∨ g = .or k

/-- Eve also has gates that test whether `p` divides the number of ones among their inputs. -/
def andOrNotMod (p : ℕ) : GateSet := fun g => andOrNot g ∨ ∃ k, g = ⟨k, fun x => p ∣ countOnes x⟩

open Classical in
/-- What a gate adds to the depth. -/
def layers (g : Gate) : ℕ := if g = notGate then 0 else 1

/-- No path through the circuit has more than `d` gates other than NOT. -/
def HasDepth (C : Circuit ι κ) (d : ℕ) : Prop :=
  ∃ depth : Fin C.size → ℕ, ∀ j, layers (C.gate j) ≤ depth j ∧ depth j ≤ d ∧
    ∀ a i, C.arg j a = .gate i → depth i + layers (C.gate j) ≤ depth j

/-- The circuit makes no use of the two free constants. -/
def MakesItsOwnConstants (C : Circuit ι κ) : Prop := ∀ b, (∀ j a, C.arg j a ≠ .const b) ∧ ∀ k, C.out k ≠ .const b

/-- A circuit of AND, OR and NOT gates, of depth `d` and with at most `s` gates and wires, computes `f`. -/
def ComputedWithin (f : X → Y) (s d : ℕ) : Prop :=
  ∃ C : Circuit (Idx X) (Idx Y), C.Over andOrNot ∧ MakesItsOwnConstants C ∧ C.size + C.wires ≤ s ∧ HasDepth C d ∧ Computes C f

/-- Given `x` and at most `s` unbiased coins, such a circuit draws from the law `f x`. -/
def SampledWithin (f : X → Law Y) (s d : ℕ) : Prop :=
  ∃ r ≤ s, ∃ g : X × Str r → Y, ComputedWithin g s d ∧ ∀ x, f x = law fun coins => g (x, coins)

/-- The properties of **Theorem 1.1**, word for word. -/
structure Properties {pk sk ct : ℕ → ℕ} (E : Family pk sk ct) : Prop where
  correct : ∀ n, (E n).Correct 0
  gen : ∀ n, SampledWithin (fun _ : Unit => (E n).gen) ((n + 2) ^ 3) 9
  enc : ∀ n, SampledWithin (Function.uncurry (E n).enc) ((n + 2) ^ 3) 9
  dec : ∀ n, ComputedWithin (Function.uncurry (E n).dec) ((n + 2) ^ 3) 9
  short : ∀ n, pk n ≤ (n + 2) ^ 3 ∧ sk n ≤ (n + 2) ^ 3 ∧ ct n ≤ (n + 2) ^ 3
  secure : ∀ (p d : ℕ) (A : ℝ), p.Prime → ∀ᶠ n : ℕ in atTop, ∀ eve : Circuit (Idx (Str (pk n) × Str (ct n))) Unit,
    eve.Over (andOrNotMod p) → HasDepth eve d → eve.size ≤ (2 : ℝ) ^ (logb 2 n ^ A) →
      let accepts (b : Bool) := ((E n).view fun _ => b).pr fun view => eve.eval (toBits view) () = true
      |accepts true - accepts false| ≤ (n : ℝ) ^ (-logb 2 n)

/-! ## Alice and Bob can afford their negations and constants -/

/-- An AND gate or an OR gate. With no inputs, it is the constant `isAnd`. -/
private abbrev andOrGate (isAnd : Bool) (k : ℕ) : Gate := ⟨k, fun x => if isAnd then ∀ a, x a else ∃ a, x a⟩

private theorem andOrNot_andOrGate (isAnd : Bool) (k : ℕ) : andOrNot (andOrGate isAnd k) :=
  .inr ⟨k, by cases isAnd <;> simp [Gate.and, Gate.or]⟩

/-- A wire that is not a constant. -/
private abbrev toSource : ι ⊕ Fin s → Source ι s := Sum.elim .input .gate

/-- A gate with free negations is an AND or an OR of literals, by De Morgan's law. A constant among its arguments either decides
the gate or can be left out. -/
private theorem exists_literals {C : Circuit ι κ} (kinds : C.Over .andOr) (j : Fin C.size) :
    ∃ k ≤ (C.gate j).arity, ∃ (isAnd : Bool) (wire : Fin k → ι ⊕ Fin C.size) (negated : Fin k → Bool),
      (∀ a, ∃ a', C.arg j a' = toSource (wire a)) ∧
      ∀ x, C.value x j = (andOrGate isAnd k).fn fun a => negated a ^^ C.wire x (toSource (wire a)) := by
  obtain ⟨string, t, compares⟩ := GateSet.andOr_iff.1 (kinds j)
  by_cases decided : ∃ a, C.arg j a = .const (!string a)
  · obtain ⟨a, mismatch⟩ := decided
    refine ⟨0, Nat.zero_le _, t, Fin.elim0, Fin.elim0, fun a => a.elim0, fun x => ?_⟩
    have differs : ¬∀ a, C.wire x (C.arg j a) = string a := fun all => by simpa [mismatch] using all a
    rw [C.value_eq, compares, decide_eq_false differs]
    cases t <;> simp
  -- Otherwise only the arguments that are not constants matter.
  let Live := {a // ∃ w, C.arg j a = toSource w}
  let live : Fin (Nat.card Live) ≃ Live := (Finite.equivFin Live).symm
  choose wire reads using fun a => (live a).2
  refine ⟨Nat.card Live, (Finite.card_subtype_le _).trans (by simp), !t, wire, fun a => t == string (live a),
    fun a => ⟨_, reads a⟩, fun x => ?_⟩
  have only_live : (∀ a, C.wire x (C.arg j a) = string a) ↔ ∀ a, C.wire x (toSource (wire a)) = string (live a) := by
    simp only [← reads]
    refine ⟨fun all a => all _, fun all a => ?_⟩
    have all : ∀ a : Live, C.wire x (C.arg j a) = string a := live.surjective.forall.2 all
    cases source : C.arg j a with
    | input i => exact source ▸ all ⟨a, .inl i, source⟩
    | gate i => exact source ▸ all ⟨a, .inr i, source⟩
    | const b => exact by_contra fun ne => decided ⟨a, source.trans (congrArg _ (Bool.eq_not.2 ne))⟩
  simp only [C.value_eq x j, compares, only_live]
  rw [Bool.eq_iff_iff]
  cases t <;> simp [-Source.value, eq_comm (a := string _)]

/-- A graph of gates without constants is a circuit. Its depth is `d` if the gates stand in `2 d` rows, with nothing but NOT gates
in the odd ones. -/
private theorem exists_of_rows {V : Type} [Fintype V] (gate : V → Gate) (arg : ∀ v, Fin (gate v).arity → ι ⊕ V) (out : κ → ι ⊕ V)
    (row : V → ℕ) (rows : ∀ v, 0 < row v ∧ row v ≤ 2 * d ∧ (gate v ≠ notGate → 2 ∣ row v))
    (below : ∀ v a u, arg v a = .inr u → row u < row v)
    (val : (ι → Bool) → V → Bool) (solves : ∀ x v, val x v = (gate v).fn fun a => (arg v a).elim x (val x))
    (kinds : ∀ v, andOrNot (gate v)) :
    ∃ C : Circuit ι κ, C.Over andOrNot ∧ MakesItsOwnConstants C ∧ C.size + C.wires = Fintype.card V + ∑ v, (gate v).arity ∧
      HasDepth C d ∧ ∀ x k, C.eval x k = (out k).elim x (val x) := by
  obtain ⟨number, ordered⟩ := Circuit.exists_listing row
  let source (w : ι ⊕ V) : Source ι (Fintype.card V) := toSource (w.map id number)
  have no_constant (w b) : source w ≠ .const b := by cases w <;> nofun
  have lower (j a i) (eq : source (arg (number.symm j) a) = .gate i) : row (number.symm i) < row (number.symm j) := by
    refine below _ a _ ?_
    generalize arg (number.symm j) a = w at eq
    cases w <;> cases eq
    simp
  let C : Circuit ι κ := ⟨Fintype.card V, fun j => gate (number.symm j), fun j a => source (arg _ a), fun k => source (out k),
    fun j a i eq => by simpa using ordered _ _ (lower j a i eq)⟩
  have read (x w) : (source w).value x (fun j => val x (number.symm j)) = w.elim x (val x) := by cases w <;> simp [source]
  have value (x) : C.value x = fun j => val x (number.symm j) :=
    C.value_unique x fun j => (solves x _).trans (congrArg _ (funext fun a => (read x _).symm))
  refine ⟨C, fun _ => kinds _, fun b => ⟨fun _ _ => no_constant _ b, fun _ => no_constant _ b⟩, ?_, ?_, fun x k => ?_⟩
  · exact congrArg _ (C.wires_eq_sum.trans (number.symm.sum_comp fun v => (gate v).arity))
  · refine ⟨fun j => row (number.symm j) / 2, fun j => ?_⟩
    obtain ⟨pos, low, even⟩ := rows (number.symm j)
    have kind : layers (C.gate j) = 0 ∨ layers (C.gate j) = 1 ∧ 2 ∣ row (number.symm j) := by
      by_cases isNot : C.gate j = notGate
      exacts [.inl (ite_eq_left isNot), .inr ⟨ite_eq_right isNot, even isNot⟩]
    dsimp only
    exact ⟨by omega, by omega, fun a i eq => by have := lower j a i eq; omega⟩
  · rw [Circuit.eval_eq, Circuit.wire, value]
    exact read x _

/-- We put a NOT gate beside each wire, and add two gates for the constants. This keeps the depth, and about triples the size. -/
theorem exists_with_notGates {C : Circuit ι κ} (kinds : C.Over .andOr) (shallow : C.DepthAtMost d) (deep : 0 < d) :
    ∃ C' : Circuit ι κ, C'.Over andOrNot ∧ MakesItsOwnConstants C' ∧ C'.size + C'.wires ≤ C.size + 3 * C.wires + 2 ∧
      HasDepth C' d ∧ C'.eval = C.eval := by
  obtain ⟨level, below⟩ := shallow
  choose k few isAnd wire negated reads literals using exists_literals kinds
  have lower {j a i} (eq : wire j a = .inr i) : (level i).val < level j :=
    (reads j a).elim fun a' h => below j a' i (by rw [h, eq]; rfl)
  -- The new gates are the old gates, the NOT gates, and the two constants.
  let V := Fin C.size ⊕ (Σ j, Fin (k j)) ⊕ Bool
  let gate : V → Gate
    | .inl j => andOrGate (isAnd j) (k j)
    | .inr (.inl _) => notGate
    | .inr (.inr b) => andOrGate b 0
  -- An old gate reads a negated wire through the NOT gate beside it. Only outputs read the constants.
  let old (w : ι ⊕ Fin C.size) : ι ⊕ V := w.map id .inl
  let arg : ∀ v, Fin (gate v).arity → ι ⊕ V
    | .inl j, a => if negated j a then .inr (.inr (.inl ⟨j, a⟩)) else old (wire j a)
    | .inr (.inl ⟨j, a⟩), _ => old (wire j a)
    | .inr (.inr _), a => a.elim0
  let out : Source ι C.size → ι ⊕ V
    | .input i => .inl i
    | .gate j => .inr (.inl j)
    | .const b => .inr (.inr (.inr b))
  -- A NOT gate stands in the row just below the gate that it serves.
  let row : V → ℕ
    | .inl j => 2 * level j + 2
    | .inr (.inl ⟨j, _⟩) => 2 * level j + 1
    | .inr (.inr _) => 2
  let val (x : ι → Bool) : V → Bool
    | .inl j => C.value x j
    | .inr (.inl ⟨j, a⟩) => !C.wire x (toSource (wire j a))
    | .inr (.inr b) => b
  have old_row {j a u} (eq : old (wire j a) = .inr u) : row u ≤ 2 * level j := by
    rcases source : wire j a with i | i <;> rw [source] at eq <;> cases eq
    exact Nat.mul_le_mul_left 2 (lower source)
  have old_val (x w) : (old w).elim x (val x) = C.wire x (toSource w) := by cases w <;> rfl
  have rows : ∀ v, 0 < row v ∧ row v ≤ 2 * d ∧ (gate v ≠ notGate → 2 ∣ row v) := by
    rintro (j | ⟨j, a⟩ | b) <;> simp [row, gate] <;> omega
  have ordered : ∀ v a u, arg v a = .inr u → row u < row v := by
    rintro (j | ⟨j, _⟩ | b) a u eq
    · simp only [arg] at eq
      split_ifs at eq
      exacts [by cases eq; exact Nat.lt_succ_self _, Nat.lt_add_right 1 (Nat.lt_succ_of_le (old_row eq))]
    · exact Nat.lt_succ_of_le (old_row eq)
    · exact a.elim0
  have solves (x) : ∀ v, val x v = (gate v).fn fun a => (arg v a).elim x (val x) := by
    rintro (j | ⟨j, a⟩ | b)
    · refine (literals j x).trans (congrArg _ (funext fun a => ?_))
      simp only [arg]
      cases negated j a
      exacts [(Bool.false_xor _).trans (old_val x _).symm, Bool.true_xor _]
    · exact congrArg not (old_val x _).symm
    · cases b <;> rfl
  have kinds : ∀ v, andOrNot (gate v) := by
    rintro (j | _ | b)
    exacts [andOrNot_andOrGate .., .inl rfl, andOrNot_andOrGate ..]
  obtain ⟨C', kinds', own, size', depth, eval⟩ :=
    exists_of_rows gate arg (fun k => out (C.out k)) row rows ordered val solves kinds
  refine ⟨C', kinds', own, ?_, depth, funext fun x => funext fun k => ?_⟩
  · have fewer : ∑ j, k j ≤ C.wires := C.wires_eq_sum ▸ Finset.sum_le_sum fun j _ => few j
    simp [V, gate, notGate] at size'
    omega
  · rw [eval, C.eval_eq]
    cases C.out k <;> rfl

theorem computedWithin_of_inAC0 {f : X → Y} {s' : ℕ} (h : InAC0 f s d) (deep : 0 < d) (room : 3 * s + 2 ≤ s') :
    ComputedWithin f s' d :=
  let ⟨_, kinds, size, shallow, computes⟩ := h
  let ⟨C', kinds', own, size', shallow', same⟩ := exists_with_notGates kinds shallow deep
  ⟨C', kinds', own, by omega, shallow', fun x => same ▸ computes x⟩

theorem sampledWithin_of_randomInAC0 {f : X → Law Y} {s' : ℕ} (h : RandomInAC0 f s d) (deep : 0 < d) (room : 3 * s + 2 ≤ s') :
    SampledWithin f s' d :=
  let ⟨r, few, g, circuit, draws⟩ := h
  ⟨r, by omega, g, computedWithin_of_inAC0 circuit deep room, draws⟩

/-! ## Eve gains nothing from her NOT gates -/

private theorem andOr_notGate : GateSet.andOr notGate :=
  GateSet.andOr_iff.2 ⟨fun _ => false, false, fun x : Fin 1 → Bool => show (!x 0) = (false ^^ ∀ i, x i = false) by simp⟩

private theorem andOrMod_of_andOrNotMod {p : ℕ} {g : Gate} (h : andOrNotMod p g) : GateSet.andOrMod p g := by
  rcases h with (rfl | ⟨k, rfl | rfl⟩) | ⟨k, rfl⟩
  · exact andOr_notGate.andOrMod
  · exact .of ⟨k, .inl rfl⟩
  · exact (GateSet.andOr_iff.2 ⟨fun _ => false, true, fun x : Fin k → Bool =>
      show decide (∃ i, x i) = (true ^^ ∀ i, x i = false) by rw [Bool.eq_iff_iff]; simp⟩).andOrMod
  · exact GateSet.andOrMod_iff.2 (.inr ⟨fun _ => true, false, fun x => by simp [countOnes_eq_card]⟩)

/-- Two NOT gates in a row cancel, so one layer of them above each layer of the other gates is enough. -/
theorem inSizeDepth_of_hasDepth {p : ℕ} {C : Circuit ι Unit} (kinds : C.Over (andOrNotMod p)) (shallow : HasDepth C d) :
    InSizeDepth (.andOrMod p) (C.eval · ()) C.size (2 * d + 1) := by
  classical
  obtain ⟨depth, spec⟩ := shallow
  let S := Finset.univ.image fun j x => C.value x j
  have mem (j) : (C.value · j) ∈ (S : Set _) := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  -- `Signed h f` says that some of the gates compute `f` or its negation in `2 h` layers.
  let Signed (h : ℕ) (f : (ι → Bool) → Bool) := ∃ t, InNetwork (.andOrMod p) S (2 * h) fun x => t ^^ f x
  have wires {h w} (gates : ∀ i, w = .gate i → depth i ≤ h ∧ Signed (depth i) (C.value · i)) : Signed h (C.wire · w) := by
    cases w with
    | input i => exact ⟨false, by simpa using .input _ i⟩
    | const b => exact ⟨false, .const _ (false ^^ b)⟩
    | gate i => exact (gates i rfl).2.imp fun _ found => found.mono subset_rfl (Nat.mul_le_mul_left 2 (gates i rfl).1)
  have unsigned {h w} : Signed h (C.wire · w) → InNetwork (.andOrMod p) S (2 * h + 1) (C.wire · w) := by
    rintro ⟨_ | _, found⟩
    · simpa only [Bool.false_xor] using found.mono subset_rfl (Nat.le_succ _)
    cases w with
    | input i => exact .input _ i
    | const b => exact .const _ b
    | gate i => simpa [notGate] using InNetwork.gate andOr_notGate.andOrMod (fun _ => found) (by simpa [notGate] using mem i)
  have gates : ∀ j, Signed (depth j) (C.value · j) := C.gate_induction fun j ih => by
    obtain ⟨pos, -, below⟩ := spec j
    have args (a) : Signed (depth j - layers (C.gate j)) (C.wire · (C.arg j a)) :=
      wires fun i eq => ⟨Nat.le_sub_of_add_le (below a i eq), ih a i eq⟩
    by_cases isNot : C.gate j = notGate
    · obtain ⟨a, negates⟩ : ∃ a, ∀ y, (C.gate j).fn y = !y a := by rw [isNot]; exact ⟨(0 : Fin 1), fun _ => rfl⟩
      obtain ⟨t, found⟩ := args a
      rw [layers, ite_eq_left isNot, Nat.sub_zero] at found
      exact ⟨!t, by simpa only [C.value_eq _ j, negates, Bool.not_xor_not] using found⟩
    · have top := InNetwork.gate (andOrMod_of_andOrNotMod (kinds j)) (fun a => unsigned (args a))
      simp only [← C.value_eq] at top
      rw [layers, ite_eq_right isNot] at pos top
      exact ⟨false, by simpa only [Bool.false_xor] using (top (mem j)).mono subset_rfl (by omega)⟩
  refine inSizeDepth_iff_network.2 ⟨S, Finset.card_image_le.trans (by simp), ?_⟩
  simpa only [C.eval_eq] using unsigned (wires (w := C.out ()) fun i _ => ⟨(spec i).2.1, gates i⟩)

/-! ## The theorem -/

/-- A family with the properties of our Theorem 1.1 has those of the printed one. -/
theorem properties {pk sk ct : ℕ → ℕ} {E : Family pk sk ct} (h : IsConstantDepthEncryption E) : Properties E := by
  have room (n : ℕ) : 3 * (n + 1) + 2 ≤ (n + 2) ^ 3 := by ring_nf; omega
  refine ⟨h.correct, fun n => sampledWithin_of_randomInAC0 (h.shallow n).gen (by omega) (room n),
    fun n => sampledWithin_of_randomInAC0 (h.shallow n).enc (by omega) (room n),
    fun n => computedWithin_of_inAC0 (h.shallow n).dec (by omega) (room n), fun n => ?_, fun p d A prime => ?_⟩
  · have : pk n ≤ n + 1 ∧ sk n ≤ n + 1 ∧ ct n ≤ n + 1 := by simpa using (h.shallow n).short
    have := room n
    omega
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n := by growth
  filter_upwards [h.secure p (2 * d + 1) ⌈A⌉₊ prime, large] with n secure large eve kinds shallow small
  have small : eve.size ≤ ⌊(2 : ℝ) ^ (logb 2 n ^ ⌈A⌉₊)⌋₊ := Nat.le_floor <| small.trans <| by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (rpow_le_rpow_of_exponent_le large (Nat.le_ceil A))
  exact secure _ (hasCircuit_bool_iff.2 ⟨_, (inSizeDepth_of_hasDepth kinds shallow).mono small le_rfl, fun _ => rfl⟩)

end ConstantDepthEncryption.AsPrinted
