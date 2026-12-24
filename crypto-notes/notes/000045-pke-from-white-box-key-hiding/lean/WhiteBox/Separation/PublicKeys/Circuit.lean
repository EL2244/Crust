import Shared.Complexity.Classes.Recognized
import WhiteBox.Separation.Queries

/-!
# The circuit that gives a bit to whoever knows a preimage

The length of its description depends neither on the bit nor on the value whose preimage it asks for.
-/

noncomputable section
namespace WhiteBox.Lockbox
open Complexity

/-- Four gates that follow wire `k`. The last is the AND of that wire with "bit `i` of `f x` is `b`". The second gate, which
negates this bit, is needed only if `b` is 0. -/
def compareBit (t k i : ℕ) (b : Bool) : List OracleGate :=
  [.query (.f (List.range t)) i, .nand (k + 1) (if b then k + 2 else k + 1), .nand k (if b then k + 1 else k + 2),
    .nand (k + 3) (k + 3)]

/-- Gates that start from the constant 1, and compare `n` bits of `f x` with `y`. -/
def compareBits (t : ℕ) (y : BitString) (n : ℕ) : List OracleGate :=
  .nand t t :: (List.range n).flatMap fun i => compareBit t (t + 4 * i) i (y.getD i false)

/-- On a preimage of `y`, this circuit outputs `μ` and its negation. On every other input it outputs zeros. -/
def circuit (t : ℕ) (y : BitString) (μ : Bool) : OracleCircuit :=
  ⟨t, compareBits t y (2 * t), if μ then [9 * t, 9 * t + 1] else [9 * t + 1, 9 * t]⟩

theorem compareBits_succ (t : ℕ) (y : BitString) (n : ℕ) :
    compareBits t y (n + 1) = compareBits t y n ++ compareBit t (t + 4 * n) n (y.getD n false) := by
  simp [compareBits, List.range_succ]

/-! ## What it computes -/

theorem bitsAt_range (x rest : BitString) : bitsAt (x ++ rest) (List.range x.length) = x :=
  List.ext_getElem (by simp [bitsAt]) fun i _ h => by simp [bitsAt, List.getElem?_append_left h, h]

variable (Γ : Query BitString → BitString)

theorem foldl_compareBit (t i : ℕ) (before : BitString) (a b : Bool) : ∃ u v w,
    (compareBit t before.length i b).foldl (fun wires g => wires ++ [g.value Γ wires]) (before ++ [a]) =
      before ++ [a, u, v, w, a && (Γ (.f (bitsAt (before ++ [a]) (List.range t)))).getD i false == b] := by
  have wire (rest : BitString) (j : ℕ) : (before ++ rest).getD (before.length + j) false = rest.getD j false := by
    simp [List.getElem?_append_right]
  have last (rest : BitString) : (before ++ rest).getD before.length false = rest.getD 0 false := wire rest 0
  simp only [compareBit, List.foldl, OracleGate.value, Query.map]
  generalize (Γ _).getD i false = c
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.append_assoc, wire, last] <;> cases a <;> cases c <;>
    exact ⟨_, _, _, rfl⟩

theorem foldl_compareBits (x y : BitString) (n : ℕ) : ∃ middle : BitString, middle.length = 4 * n ∧
    (compareBits x.length y n).foldl (fun wires g => wires ++ [g.value Γ wires]) x =
      x ++ middle ++ [(List.range n).all fun i => (Γ (.f x)).getD i false == y.getD i false] := by
  induction n with
  | zero => exact ⟨[], rfl, by simp [compareBits, OracleGate.value]⟩
  | succ n ih =>
    obtain ⟨middle, length, ih⟩ := ih
    rw [List.range_succ, List.all_append]
    generalize (List.range n).all _ = a at ih ⊢
    obtain ⟨u, v, w, step⟩ := foldl_compareBit Γ x.length n (x ++ middle) a (y.getD n false)
    rw [List.length_append, length] at step
    refine ⟨middle ++ [a, u, v, w], by simp [length, Nat.mul_succ], ?_⟩
    rw [compareBits_succ, List.foldl_append, ih, step]
    simp [bitsAt_range]

theorem run_circuit (Γ : ObfuscationOracle) {t : ℕ} {y : BitString} (long : y.length = 2 * t) (μ : Bool) (x : BitString) :
    (circuit t y μ).run Γ.ask x = if Γ.ask (.f (bitsAt x (List.range t))) = y then [μ, !μ] else [false, false] := by
  have length : (bitsAt x (List.range t)).length = t := by simp [bitsAt]
  simp only [OracleCircuit.run, circuit]
  generalize bitsAt x (List.range t) = x at length ⊢
  subst length
  obtain ⟨middle, length, wires⟩ := foldl_compareBits Γ.ask x y (2 * x.length)
  have hit : ((List.range (2 * x.length)).all fun i => (Γ.ask (.f x)).getD i false == y.getD i false) =
      decide (Γ.ask (.f x) = y) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun same => List.ext_getElem (by rw [Γ.length_f, long]) fun i h h' => ?_, fun same => by simp [same]⟩
    simpa [h, h'] using same i (List.mem_range.2 (long ▸ h'))
  rw [wires, hit, show 9 * x.length = (x ++ middle).length by rw [List.length_append]; omega]
  generalize x ++ middle = before
  by_cases same : Γ.ask (.f x) = y <;> cases μ <;> simp [same, bitsAt]

/-! ## Its description -/

theorem codeLength_circuit (t : ℕ) (y : BitString) (μ : Bool) :
    codeLength (circuit t y μ) = codeLength (circuit t [] false) := by
  have nand (i j : ℕ) : (enc (OracleGate.nand i j)).size = 1 + ((enc i).size + (enc j).size + 1) + 1 := rfl
  have whole (C : OracleCircuit) :
      (enc C).size = (enc C.inputs).size + ((enc C.gates).size + (enc C.outputs).size + 1) + 1 := rfl
  have gates (n : ℕ) : (enc (compareBits t y n)).size = (enc (compareBits t [] n)).size := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [compareBits_succ, compareBits_succ, ← Nat.add_left_inj (n := 1), size_enc_append, size_enc_append, ih]
      cases y.getD n false <;> simp +arith [compareBit, size_enc_cons, nand, size_enc_nat]
  cases μ <;> simp +arith [codeLength_eq, whole, circuit, gates, size_enc_cons]

variable {α : Type} {e : α → Tree} {i j : α → ℕ}

@[local ptime] theorem ptime_nand (hi : PTime e i) (hj : PTime e j) : PTime e fun a => OracleGate.nand (i a) (j a) :=
  (hi.pair hj).inl (γ := fun _ => Query (List ℕ) × ℕ)

@[local ptime] theorem ptime_query {q : α → Query (List ℕ)} (hq : PTime e q) (hi : PTime e i) :
    PTime e fun a => OracleGate.query (q a) (i a) := (hq.pair hi).inr (β := fun _ => ℕ × ℕ)

@[local ptime] theorem ptime_mk {gates : α → List OracleGate} {outputs : α → List ℕ} (hi : PTime e i) (hg : PTime e gates)
    (ho : PTime e outputs) : PTime e fun a => OracleCircuit.mk (i a) (gates a) (outputs a) := hi.pair (hg.pair ho)

@[ptime] theorem ptime_circuit {y : α → BitString} {μ : α → Bool} (hi : PTime e i) (hy : PTime e y) (hμ : PTime e μ) :
    PTime e fun a => circuit (i a) (y a) (μ a) := by unfold circuit compareBits compareBit; ptime

/-- Descriptions of circuits can be told from other strings, so a machine may output them. -/
theorem recognized_circuit : Recognized e fun _ => OracleCircuit := by
  have queries : Recognized e fun _ => Query (List ℕ) :=
    .of_codes (β := fun _ => List ℕ ⊕ List ℕ × List ℕ ⊕ List ℕ × List ℕ) (by ptime)
      (fun _ => fun | .f x => .inl x | .obf C r => .inr (.inl (C, r)) | .eval h x => .inr (.inr (h, x)))
      (by rintro _ (_ | _ | _) <;> rfl) fun _ => fun
        | .inl x => ⟨.f x, rfl⟩ | .inr (.inl (C, r)) => ⟨.obf C r, rfl⟩ | .inr (.inr (h, x)) => ⟨.eval h x, rfl⟩
  have gates : Recognized e fun _ => OracleGate :=
    .of_codes (β := fun _ => ℕ × ℕ ⊕ Query (List ℕ) × ℕ) (by ptime)
      (fun _ => fun | .nand i j => .inl (i, j) | .query q i => .inr (q, i)) (by rintro _ (_ | _) <;> rfl) fun _ => fun
        | .inl (i, j) => ⟨.nand i j, rfl⟩ | .inr (q, i) => ⟨.query q i, rfl⟩
  exact .of_codes (β := fun _ => ℕ × List OracleGate × List ℕ) (by ptime) (fun _ C => (C.inputs, C.gates, C.outputs))
    (fun _ _ => rfl) fun _ z => ⟨⟨z.1, z.2.1, z.2.2⟩, rfl⟩

end WhiteBox.Lockbox
