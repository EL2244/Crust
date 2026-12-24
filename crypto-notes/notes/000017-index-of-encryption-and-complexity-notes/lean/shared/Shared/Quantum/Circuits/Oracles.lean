import Shared.Quantum.Circuits.Implementable

/-! # Circuits with oracle gates -/

noncomputable section
namespace Shared.Quantum
open Matrix Function
variable {G : Set QGate} {N K ι κ : Type} {Q : N → Type}

def QOracleGate.relabel (w : ι ↪ κ) : QOracleGate G Q ι → QOracleGate G Q κ
  | .gate g => .gate (g.relabel w)
  | .query n u => .query n (u.trans w)

namespace QOracleCircuit

/-- The same circuit on the qubits `w`. -/
def relabel (C : QOracleCircuit G Q ι) (w : ι ↪ κ) : QOracleCircuit G Q κ := C.map (QOracleGate.relabel w)

@[simp] theorem length_relabel (C : QOracleCircuit G Q ι) (w : ι ↪ κ) : (C.relabel w).length = C.length := List.length_map _

@[simp] theorem queries_nil : queries ([] : QOracleCircuit G Q ι) = 0 := rfl

@[simp] theorem queries_gate (g : PlacedGate G ι) (C : QOracleCircuit G Q ι) : queries (.gate g :: C) = queries C :=
  List.countP_cons_of_neg Bool.false_ne_true

@[simp] theorem queries_query (n : N) (w : Q n ↪ ι) (C : QOracleCircuit G Q ι) : queries (.query n w :: C) = queries C + 1 :=
  List.countP_cons_of_pos rfl

@[simp] theorem queries_append (C D : QOracleCircuit G Q ι) : queries (C ++ D) = queries C + queries D := List.countP_append

@[simp] theorem queries_relabel (C : QOracleCircuit G Q ι) (w : ι ↪ κ) : (C.relabel w).queries = C.queries := by
  unfold relabel
  induction C with
  | nil => rfl
  | cons g C ih => cases g <;> simp [QOracleGate.relabel, ih]

@[simp] theorem queries_map_gate (C : QCircuit G ι) : queries (C.map (QOracleGate.gate (Q := Q))) = 0 := by
  induction C with
  | nil => rfl
  | cons g C ih => simpa using ih

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (O : ∀ n, Op (Q n → Bool))

@[simp] theorem op_append (C D : QOracleCircuit G Q ι) : op (C ++ D) O = op D O * op C O := by
  induction C with
  | nil => simp [op]
  | cons g C ih => cases g <;> simp [op, ih, Matrix.mul_assoc]

@[simp] theorem op_relabel (C : QOracleCircuit G Q ι) (w : ι ↪ κ) : (C.relabel w).op O = onWires w (C.op O) := by
  unfold relabel
  induction C with
  | nil => exact (onWires_one w).symm
  | cons g C ih => cases g <;> simp [op, QOracleGate.relabel, ih, onWires_mul, onWires_onWires, PlacedGate.op_relabel]

@[simp] theorem op_map_gate (C : QCircuit G ι) : op (C.map QOracleGate.gate) O = C.op := by
  induction C with
  | nil => rfl
  | cons g C ih => simp [op, ih]

variable [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)] {O}

theorem isUnitary_op (hG : UnitaryGates G) (hO : ∀ n, IsUnitary (O n)) : ∀ C : QOracleCircuit G Q ι, IsUnitary (C.op O)
  | [] => isUnitary_one
  | .gate g :: C => IsIsometry.mul (isUnitary_op hG hO C) (IsIsometry.onWires (hG _ g.mem) g.wires)
  | .query n w :: C => IsIsometry.mul (isUnitary_op hG hO C) (IsIsometry.onWires (hO n) w)

/-- Every oracle gate is replaced by a circuit for the oracle. These circuits share their ancillas. -/
theorem implementable {c b d : ℕ} (hO : ∀ n, Implementable G (O n) c b d) (C : QOracleCircuit G Q ι) :
    Implementable G (C.op O) (C.length + C.queries * c) b (C.length + C.queries * d) := by
  induction C with
  | nil => exact .one
  | cons g C ih =>
    cases g with
    | gate g => exact (ih.mul (.gate (a := b) g.mem g.wires)).mono (by simp) (by omega) (by simp)
    | query n w =>
      exact (ih.mul ((hO n).onWires w)).mono (by simp [Nat.succ_mul]; omega) (by omega) (by simp [Nat.succ_mul]; omega)

end QOracleCircuit

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- One circuit, with at most `s` gates of which at most `q` are queries, and with `a` clean ancillas, applies `U k` whenever
its oracles are `O k`. -/
def OracleImplementable (G : Set QGate) (O : K → ∀ n, Op (Q n → Bool)) (U : K → Op (ι → Bool)) (s q a : ℕ) : Prop :=
  ∃ C : QOracleCircuit G Q (ι ⊕ Fin a), C.length ≤ s ∧ C.queries ≤ q ∧ ∀ k, Implements (C.op (O k)) (U k)

namespace OracleImplementable
variable {O : K → ∀ n, Op (Q n → Bool)} {U U' : K → Op (ι → Bool)} {s s' q q' a a' : ℕ}

theorem of_circuit (C : QOracleCircuit G Q (ι ⊕ κ)) (h : ∀ k, Implements (C.op (O k)) (U k)) (hs : C.length ≤ s)
    (hq : C.queries ≤ q) (ha : Fintype.card κ ≤ a) : OracleImplementable G O U s q a := by
  obtain ⟨u⟩ : Nonempty (κ ↪ Fin a) := Embedding.nonempty_of_card_le (by simpa using ha)
  refine ⟨C.relabel ((Embedding.refl ι).sumMap u), by simpa using hs, by simpa using hq, fun k => ?_⟩
  simpa only [QOracleCircuit.op_relabel, onWires_refl] using (h k).relabel (Embedding.refl ι) u

theorem mono (h : OracleImplementable G O U s q a) (hs : s ≤ s') (hq : q ≤ q') (ha : a ≤ a') :
    OracleImplementable G O U s' q' a' :=
  let ⟨C, size, queries, h⟩ := h
  of_circuit C h (size.trans hs) (queries.trans hq) (by simpa using ha)

protected theorem congr (h : OracleImplementable G O U s q a) (e : ∀ k, U k = U' k) : OracleImplementable G O U' s q a :=
  funext e ▸ h

protected theorem const {V : Op (ι → Bool)} {d : ℕ} (h : Implementable G V s a d) : OracleImplementable G O (fun _ => V) s 0 a :=
  let ⟨C, size, _, h⟩ := h
  ⟨C.map .gate, by simpa using size, by simp, fun _ => by rwa [QOracleCircuit.op_map_gate]⟩

protected theorem query (n : N) (w : Q n ↪ ι) : OracleImplementable G O (fun k => onWires w (O k n)) 1 1 a :=
  ⟨[.query n (w.trans Embedding.inl)], le_rfl, by simp, fun k => by
    simpa only [QOracleCircuit.op, Matrix.one_mul, onWires_onWires] using implements_onWires_inl (κ := Fin a) (onWires w (O k n))⟩

protected theorem mul (h : OracleImplementable G O U s q a) (h' : OracleImplementable G O U' s' q' a') :
    OracleImplementable G O (fun k => U k * U' k) (s + s') (q + q') (max a a') := by
  obtain ⟨C, size, queries, h⟩ := h.mono le_rfl le_rfl (le_max_left a a')
  obtain ⟨C', size', queries', h'⟩ := h'.mono le_rfl le_rfl (le_max_right a a')
  exact ⟨C' ++ C, by rw [List.length_append]; omega, by rw [QOracleCircuit.queries_append]; omega,
    fun k => by rw [QOracleCircuit.op_append]; exact (h k).mul (h' k)⟩

theorem of_evolve {U : K → ℕ → Op (ι → Bool)} : ∀ {n : ℕ}, (∀ t < n, OracleImplementable G O (U · t) s q a) →
    OracleImplementable G O (fun k => evolve (U k) n) (n * s) (n * q) a
  | 0, _ => ⟨[], Nat.zero_le _, Nat.zero_le _, fun _ => implements_one⟩
  | n + 1, h => ((h n n.lt_succ_self).mul (of_evolve fun t ht => h t (Nat.lt_succ_of_lt ht))).mono
      (by rw [Nat.succ_mul, add_comm]) (by rw [Nat.succ_mul, add_comm]) (max_self a).le

protected theorem onWires (h : OracleImplementable G O U s q a) (w : ι ↪ κ) :
    OracleImplementable G O (fun k => Quantum.onWires w (U k)) s q a :=
  let ⟨C, size, queries, h⟩ := h
  ⟨C.relabel (w.sumMap (Embedding.refl _)), by simpa using size, by simpa using queries,
    fun k => by rw [QOracleCircuit.op_relabel]; exact (h k).relabel _ _⟩

/-- Qubits that are returned to |0⟩ can be counted as ancillas. -/
theorem hide {V : K → Op (ι ⊕ κ → Bool)} (hV : OracleImplementable G O V s q a) (h : ∀ k, Implements (V k) (U k)) :
    OracleImplementable G O U s q (Fintype.card κ + a) :=
  let ⟨C, size, queries, hC⟩ := hV
  of_circuit (C.relabel (Equiv.sumAssoc ι κ (Fin a)).toEmbedding)
    (fun k => by rw [QOracleCircuit.op_relabel]; exact (hC k).trans (h k)) (by simpa using size) (by simpa using queries) (by simp)

/-- If the oracles have circuits, then so has the operator. -/
theorem fill [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)] (h : OracleImplementable G O U s q a) {k : K} {c b d : ℕ}
    (hO : ∀ n, Implementable G (O k n) c b d) : Implementable G (U k) (s + q * c) (a + b) (s + q * d) :=
  let ⟨C, size, queries, hC⟩ := h
  ((C.implementable hO).hide (hC k)).mono (Nat.add_le_add size (Nat.mul_le_mul_right c queries)) (by simp)
    (Nat.add_le_add size (Nat.mul_le_mul_right d queries))

end OracleImplementable

end Shared.Quantum
