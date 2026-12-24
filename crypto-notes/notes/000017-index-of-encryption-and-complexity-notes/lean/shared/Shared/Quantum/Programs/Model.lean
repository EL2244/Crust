import Shared.Quantum.Circuits.Wires

/-! # Circuits with a weighted oracle

A model fixes the gates and the cost of a query. `Exactly c U` says that one circuit of cost at most `c` applies `U H` when the
oracle is `H`. This is the only file that handles lists of gates. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function

/-- The gates are unitaries on at most three qubits. They are closed under inverses, and include the Hadamard gate, diag(1, i)
and the permutations of three bits. The oracle is a function on bit strings, and a query counts as `queryCost` gates. -/
class Model : Type 1 where
  gates : Set QGate
  small : gates ⊆ gatesOn 3
  inverse : ∀ g ∈ gates, ⟨g.arity, g.matrixᴴ⟩ ∈ gates
  hadamard : .hadamard ∈ gates
  phase : ⟨1, oneQubit 1 0 0 Complex.I⟩ ∈ gates
  perm : ∀ π : Equiv.Perm (Fin 3 → Bool), ⟨3, basisMap π⟩ ∈ gates
  /-- The positions of the oracle's input and output. -/
  In : Type
  Out : Type
  [fintypeIn : Fintype In]
  [fintypeOut : Fintype Out]
  [decidableIn : DecidableEq In]
  [decidableOut : DecidableEq Out]
  queryCost : ℕ
  /-- A query has at most four qubits for each gate that it counts as. -/
  query_le : Fintype.card In + Fintype.card Out ≤ 4 * queryCost

attribute [reducible, instance] Model.fintypeIn Model.fintypeOut Model.decidableIn Model.decidableOut

theorem exists_trans_eq {ι κ μ : Type} (u : μ ↪ ι) (w : κ ↪ ι) (h : ∀ m, u m ∈ Set.range w) : ∃ v : μ ↪ κ, v.trans w = u := by
  choose v hv using h
  exact ⟨⟨v, fun a b e => u.injective (by rw [← hv, ← hv, e])⟩, Embedding.ext hv⟩

variable [Model] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The functions that can serve as the oracle. -/
def Oracle : Type := (Model.In → Bool) → Model.Out → Bool

instance : Nonempty Oracle := ⟨fun _ _ => false⟩
instance : Fintype Oracle := inferInstanceAs (Fintype (_ → _))

/-- The qubits of a query. -/
abbrev Model.Query (_ : Unit) : Type := Model.In ⊕ Model.Out

/-- The number of gates, where a query counts as `queryCost` gates. -/
def Model.cost (C : QOracleCircuit Model.gates Model.Query ι) : ℕ :=
  (C.map fun | .gate _ => 1 | .query _ _ => Model.queryCost).sum

/-- One circuit of cost at most `c`, with no ancillas, applies `U H` when the oracle is `H`. -/
def Exactly (c : ℝ) (U : Oracle → Op (ι → Bool)) : Prop :=
  ∃ C : QOracleCircuit Model.gates Model.Query ι, Model.cost C ≤ c ∧ ∀ H : Oracle, C.op (fun _ => xorOracle H) = U H

theorem Oracle.involution (H : Oracle) : IsUnitary (xorOracle H) ∧ (xorOracle H)ᴴ = xorOracle H := by
  have h : Involutive fun z : Model.Query () → Bool =>
      Sum.elim (z ∘ Sum.inl) fun k => xor (z (.inr k)) (H (z ∘ Sum.inl) k) := fun z => by
    ext (i | k) <;> simp
  exact ⟨isIsometry_basisMap h.injective, conjTranspose_basisMap h.toPerm⟩

namespace Exactly
variable {c c' : ℝ} {U U' : Oracle → Op (ι → Bool)}

theorem nonneg : Exactly c U → 0 ≤ c | ⟨_, h, _⟩ => (Nat.cast_nonneg _).trans h

theorem mono : Exactly c U → c ≤ c' → Exactly c' U | ⟨C, h, e⟩, hc => ⟨C, h.trans hc, e⟩

theorem congr (h : Exactly c U) (e : ∀ H, U H = U' H) : Exactly c U' := funext e ▸ h

theorem one : Exactly 0 fun _ => (1 : Op (ι → Bool)) := ⟨[], by simp [Model.cost], fun _ => rfl⟩

theorem gate {g : QGate} (hg : g ∈ Model.gates) (w : Fin g.arity ↪ ι) : Exactly 1 fun _ => onWires w g.matrix :=
  ⟨[.gate ⟨g, hg, w⟩], by simp [Model.cost], fun _ => Matrix.one_mul _⟩

theorem query (w : Model.Query () ↪ ι) : Exactly Model.queryCost fun H => onWires w (xorOracle H) :=
  ⟨[.query () w], by simp [Model.cost], fun _ => Matrix.one_mul _⟩

theorem andThen : Exactly c U → Exactly c' U' → Exactly (c + c') fun H => U' H * U H
  | ⟨C, h, e⟩, ⟨C', h', e'⟩ => by
    refine ⟨C ++ C', le_trans (by simp [Model.cost]) (add_le_add h h'), fun H => ?_⟩
    simp only [← e, ← e']
    clear h e
    induction C with
    | nil => exact (Matrix.mul_one _).symm
    | cons g C ih => cases g <;> simp only [List.cons_append, QOracleCircuit.op, ih, Matrix.mul_assoc]

/-- Every circuit is a product of gates and queries. -/
theorem induction {motive : ℝ → (Oracle → Op (ι → Bool)) → Prop} (h : Exactly c U)
    (mono : ∀ c c' U, motive c U → c ≤ c' → motive c' U) (one : motive 0 fun _ => 1)
    (andThen : ∀ c c' U U', motive c U → motive c' U' → motive (c + c') fun H => U' H * U H)
    (gate : ∀ g ∈ Model.gates, ∀ w, motive 1 fun _ => onWires w g.matrix)
    (query : ∀ w : Model.Query () ↪ ι, motive Model.queryCost fun H => onWires w (xorOracle H)) : motive c U := by
  obtain ⟨C, h, e⟩ := h
  rw [← funext e]
  refine mono _ _ _ ?_ h
  clear h e
  induction C with
  | nil => exact mono _ _ _ one (Nat.cast_nonneg _)
  | cons g C ih =>
    cases g with
    | gate g => exact mono _ _ _ (andThen _ _ _ _ (gate _ g.mem g.wires) ih) (by simp [Model.cost])
    | query _ w => exact mono _ _ _ (andThen _ _ _ _ (query w) ih) (by simp [Model.cost])

theorem isUnitary (h : Exactly c U) (H : Oracle) : IsUnitary (U H) :=
  h.induction (motive := fun _ U => IsUnitary (U H)) (fun _ _ _ h _ => h) isUnitary_one
    (fun _ _ _ _ h h' => IsIsometry.mul h' h) (fun _ hg w => IsIsometry.onWires (Model.small hg).2 w)
    fun w => IsIsometry.onWires H.involution.1 w

theorem inverse (h : Exactly c U) : Exactly c fun H => (U H)ᴴ :=
  h.induction (motive := fun c U => Exactly c fun H => (U H)ᴴ) (fun _ _ _ => mono) (one.congr (by simp))
    (fun _ _ _ _ h h' => ((h'.andThen h).mono (add_comm _ _).le).congr (by simp))
    (fun g hg w => (gate (Model.inverse g hg) w).congr fun _ => (conjTranspose_onWires _ _).symm)
    fun w => (query w).congr fun H => by rw [conjTranspose_onWires, H.involution.2]

theorem embed (h : Exactly c U) (w : ι ↪ κ) : Exactly c fun H => onWires w (U H) :=
  h.induction (motive := fun c U => Exactly c fun H => onWires w (U H)) (fun _ _ _ => mono) (one.congr (by simp))
    (fun _ _ _ _ h h' => (h.andThen h').congr fun _ => (onWires_mul _ _ _).symm)
    (fun _ hg _ => (gate hg _).congr fun _ => (onWires_onWires _ _ _).symm)
    fun _ => (query _).congr fun _ => (onWires_onWires _ _ _).symm

/-- A circuit of cost `c` touches at most `4c` qubits. -/
theorem support (h : Exactly c U) : ∃ S : Finset ι, S.card ≤ 4 * c ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (w : κ ↪ ι),
    (∀ i ∈ S, i ∈ Set.range w) → ∃ W, Exactly c W ∧ ∀ H, U H = onWires w (W H) := by
  refine h.induction (motive := fun c U => ∃ S : Finset ι, S.card ≤ 4 * c ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (w : κ ↪ ι), (∀ i ∈ S, i ∈ Set.range w) → ∃ W, Exactly c W ∧ ∀ H, U H = onWires w (W H)) ?_ ?_ ?_ ?_ ?_
  · rintro c c' U ⟨S, hS, h⟩ hc
    exact ⟨S, by linarith, fun κ _ _ w hw => (h κ w hw).imp fun _ h => ⟨h.1.mono hc, h.2⟩⟩
  · exact ⟨∅, by simp, fun κ _ _ w _ => ⟨_, one, by simp⟩⟩
  · rintro c c' U U' ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    have : ((S ∪ S').card : ℝ) ≤ S.card + S'.card := by exact_mod_cast Finset.card_union_le S S'
    refine ⟨S ∪ S', by linarith, fun κ _ _ w hw => ?_⟩
    obtain ⟨W, hW, e⟩ := h κ w fun i hi => hw i (by simp [hi])
    obtain ⟨W', hW', e'⟩ := h' κ w fun i hi => hw i (by simp [hi])
    exact ⟨_, hW.andThen hW', fun H => by simp only [e, e', onWires_mul]⟩
  · intro g hg u
    refine ⟨Finset.univ.map u, by simpa using (Model.small hg).1.trans (Nat.le_succ 3), fun κ _ _ w hw => ?_⟩
    obtain ⟨v, rfl⟩ := exists_trans_eq u w fun m => hw _ (by simp)
    exact ⟨_, gate hg v, fun _ => (onWires_onWires _ _ _).symm⟩
  · intro u
    have : (Fintype.card Model.In + Fintype.card Model.Out : ℝ) ≤ 4 * Model.queryCost := by exact_mod_cast Model.query_le
    refine ⟨Finset.univ.map u, by simpa using this, fun κ _ _ w hw => ?_⟩
    obtain ⟨v, rfl⟩ := exists_trans_eq u w fun m => hw _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
    exact ⟨_, query v, fun _ => (onWires_onWires _ _ _).symm⟩

end Exactly
end Shared.Quantum
