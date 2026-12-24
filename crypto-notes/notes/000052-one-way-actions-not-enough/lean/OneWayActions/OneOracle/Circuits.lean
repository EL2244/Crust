import Shared.Complexity.Boolean.Basic
import Shared.Cryptography.Ideal.Simulation

/-!
# There are few small circuits

A circuit with oracle gates is given by a short description that does not mention the oracle. Each description is an
algorithm with few queries, so a union bound over these algorithms covers all circuits, even if they are chosen after the
oracle.
-/

noncomputable section
namespace OneWayActions.Circuits
open Complexity Cryptography Classical

variable (ι κ : Type) (S : ℕ)

/-- An input, a constant, or one of `S` gates. -/
abbrev Wire : Type := ι ⊕ Bool ⊕ Fin S

/-- A function of two bits, or `none` for the oracle, with a list of at most `S` wires. -/
abbrev GateCode : Type := Option (Bool → Bool → Bool) × Σ k : Fin (S + 1), Fin k → Wire ι S

/-- The gates and the output wires. -/
abbrev Description : Type := (Fin S → GateCode ι S) × (κ → Wire ι S)

variable {ι κ S}

/-- The algorithm that evaluates a gate, given the values of the wires. -/
def evalGate (g : GateCode ι S) (v : Wire ι S → Bool) : QueryAlg (List Bool) Bool Bool :=
  let l := List.ofFn fun a => v (g.2.2 a)
  g.1.elim (.query l) fun f => .ret (f (l.getD 0 false) (l.getD 1 false))

/-- The algorithm that evaluates the first `j` gates. -/
def evalGates (gates : Fin S → GateCode ι S) (x : ι → Bool) : ∀ j ≤ S, QueryAlg (List Bool) Bool (Fin S → Bool)
  | 0, _ => .ret fun _ => false
  | j + 1, lt => (evalGates gates x j (Nat.le_of_lt lt)).bind fun v =>
      (evalGate (gates ⟨j, lt⟩) (Sum.elim x (Sum.elim id v))).map (Function.update v ⟨j, lt⟩)

/-- The algorithm that evaluates a circuit. -/
def eval (d : Description ι κ S) (x : ι → Bool) : QueryAlg (List Bool) Bool (κ → Bool) :=
  (evalGates d.1 x S le_rfl).map fun v k => Sum.elim x (Sum.elim id v) (d.2 k)

/-- Its queries have total length at most `S²`. -/
theorem costsAtMost_eval (d : Description ι κ S) (x : ι → Bool) : (eval d x).CostsAtMost List.length (S ^ 2) := by
  have gate (g : GateCode ι S) (v) : (evalGate g v).CostsAtMost List.length S := by
    obtain ⟨_ | f, k, wires⟩ := g <;> simp [evalGate, Fin.is_le]
  have gates (j) (le : j ≤ S) : (evalGates d.1 x j le).CostsAtMost List.length (j * S) := by
    induction j with
    | zero => trivial
    | succ j ih => exact Nat.succ_mul j S ▸ (ih _).bind fun v => (gate _ _).map _
  exact sq S ▸ (gates S le_rfl).map _

/-! ## Every circuit has a description -/

variable {O : List Bool → Bool}

/-- Every gate has a code. -/
theorem exists_gateCode {g : Gate} (two : 2 ≤ S) (h : GateSet.oracle O S g) (wires : Fin g.arity → Wire ι S) :
    ∃ code : GateCode ι S, ∀ v, (evalGate code v).run O = g.fn fun a => v (wires a) := by
  rcases h with (binary : g.arity ≤ 2) | ⟨small, asks⟩
  · refine ⟨(some fun a b => g.fn fun i => if i.val = 0 then a else b, ⟨⟨g.arity, by omega⟩, wires⟩), fun v => ?_⟩
    refine congrArg g.fn (funext fun ⟨i, lt⟩ => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [lt]
  · exact ⟨(none, ⟨⟨g.arity, by omega⟩, wires⟩), fun v => (asks _).symm⟩

/-- The wires of a circuit with `s ≤ S` gates. -/
def wireOf {s : ℕ} (le : s ≤ S) : Source ι s → Wire ι S
  | .input i => .inl i
  | .const b => .inr (.inl b)
  | .gate j => .inr (.inr (j.castLE le))

/-- If a description starts with codes for the gates of `C`, then the algorithm finds the values of those gates. -/
theorem run_evalGates {C : Circuit ι κ} (size : C.size ≤ S) {gates : Fin S → GateCode ι S}
    (codes : ∀ i v, (evalGate (gates (i.castLE size)) v).run O = (C.gate i).fn fun a => v (wireOf size (C.arg i a)))
    (x : ι → Bool) {j : ℕ} (le : j ≤ S) (i : Fin C.size) (lt : i < j) :
    (evalGates gates x j le).run O (i.castLE size) = C.value x i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [evalGates, QueryAlg.run_bind, QueryAlg.run_map]
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with earlier | rfl
    · rw [Function.update_of_ne (Fin.ne_of_val_ne earlier.ne), ih _ i earlier]
    refine (Function.update_self _ _ _).trans ((codes i _).trans ?_)
    rw [C.value_eq]
    refine congrArg _ (funext fun a => ?_)
    cases source : C.arg i a with
    | gate i' => exact ih _ i' (C.acyclic i a i' source)
    | _ => rfl

/-- Every circuit of size `S` has a description. -/
theorem exists_description {A : (ι → Bool) → κ → Bool} (two : 2 ≤ S) (h : MapInSize (.oracle O S) A S) :
    ∃ d : Description ι κ S, A = fun x => (eval d x).run O := by
  obtain ⟨C, allowed, size, rfl⟩ := h
  choose code correct using fun j => exists_gateCode two (allowed j) fun a => wireOf size (C.arg j a)
  let gates (j : Fin S) : GateCode ι S := if h : j < C.size then code ⟨j, h⟩ else (none, ⟨0, Fin.elim0⟩)
  have same (i : Fin C.size) : gates (i.castLE size) = code i := dite_eq_left i.2
  refine ⟨(gates, fun k => wireOf size (C.out k)), funext fun x => funext fun k => ?_⟩
  simp only [C.eval_eq, eval, QueryAlg.run_map]
  cases C.out k with
  | gate i => exact (run_evalGates size (fun i => same i ▸ correct i) x le_rfl i (i.2.trans_le size)).symm
  | _ => rfl

/-! ## Counting the descriptions -/

/-- The exponent is cubic, where the paper's is quadratic, because each of the `S` gates may have `S` wires. -/
theorem card_description_le [Finite ι] [Finite κ] (large : 8 ≤ S) (inputs : Nat.card ι ≤ S) (outputs : Nat.card κ ≤ S) :
    Nat.card (Description ι κ S) ≤ 2 ^ (2 * S ^ 3) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  simp only [Nat.card_eq_fintype_card] at inputs outputs ⊢
  have room : 17 * (S + 1) ≤ 2 ^ S := by
    clear inputs outputs
    induction S, large using Nat.le_induction <;> omega
  have wires (k) (le : k ≤ S) : Fintype.card (Wire ι S) ^ k ≤ (2 ^ S) ^ S :=
    (Nat.pow_le_pow_left (by simp; omega) k).trans (Nat.pow_le_pow_right (Nat.two_pow_pos S) le)
  have gate : Fintype.card (GateCode ι S) ≤ 2 ^ S * (2 ^ S) ^ S :=
    calc _ = 17 * ∑ k : Fin (S + 1), Fintype.card (Wire ι S) ^ k.val := by simp
      _ ≤ 17 * ∑ _k : Fin (S + 1), (2 ^ S) ^ S := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun k _ => wires k k.is_le)
      _ ≤ _ := le_of_eq_of_le (by simp [mul_assoc]) (Nat.mul_le_mul_right _ room)
  calc _ = Fintype.card (GateCode ι S) ^ S * Fintype.card (Wire ι S) ^ Fintype.card κ := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    _ ≤ (2 ^ S * (2 ^ S) ^ S) ^ S * (2 ^ S) ^ S := Nat.mul_le_mul (Nat.pow_le_pow_left gate S) (wires _ outputs)
    _ = 2 ^ (S ^ 3 + 2 * S ^ 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_right (S ^ 2) large, Nat.zero_le (S ^ 2)])

end OneWayActions.Circuits
