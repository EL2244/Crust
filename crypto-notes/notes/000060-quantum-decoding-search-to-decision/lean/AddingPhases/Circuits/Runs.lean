import AddingPhases.Circuits.Layers
import Shared.Quantum.Circuits.Oracles

/-!
# Operators that a list of gates applies

Lists of gates can be joined, moved to other qubits, run backwards and run side by side.
-/

noncomputable section
namespace AddingPhases
open Matrix Function Shared.Quantum

variable {N ι κ : Type} {kind : N → OracleKind}

/-- A value for each of the random oracles. -/
abbrev Tables (kind : N → OracleKind) : Type := ∀ a, (kind a).Table

/-- The unitaries that answer the queries. -/
abbrev oracles (o : Tables kind) (a : N) : Op ((kind a).Qubits → Bool) := xorOracle (o a)

/-- A query is its own inverse. -/
theorem oracles_involution (o : Tables kind) (a : N) : IsUnitary (oracles o a) ∧ (oracles o a)ᴴ = oracles o a := by
  have h : Involutive fun z : (kind a).Qubits → Bool =>
      Sum.elim (z ∘ Sum.inl) fun k => xor (z (.inr k)) (o a (z ∘ Sum.inl) k) := fun z => by ext (i | k) <;> simp
  exact ⟨isIsometry_basisMap h.injective, conjTranspose_basisMap h.toPerm⟩

/-! ## Moving and inverting gates -/

theorem Gate.qubits_relabel (w : ι ↪ κ) (g : Gate kind ι) : Gate.qubits (g.relabel w) = w '' g.qubits := by
  cases g <;> exact Set.range_comp w _

theorem size_map {N' : Type} {kind' : N' → OracleKind} (C : List (Gate kind ι)) {f : Gate kind ι → Gate kind' κ}
    (h : ∀ g, (f g).size = g.size) : ((C.map f).map Gate.size).sum = (C.map Gate.size).sum := by
  simp only [List.map_map, comp_def, h]

theorem size_relabel (C : List (Gate kind ι)) (w : ι ↪ κ) :
    ((QOracleCircuit.relabel C w).map Gate.size).sum = (C.map Gate.size).sum :=
  size_map C fun g => by cases g <;> rfl

theorem FitsInLayers.relabel {C : List (Gate kind ι)} {d : ℕ} (h : FitsInLayers C d) (w : ι ↪ κ) :
    FitsInLayers (QOracleCircuit.relabel C w) d := by
  refine h.map (fun g => by cases g <;> rfl) fun g g' => ?_
  rw [Gate.Overlaps, Gate.qubits_relabel, Gate.qubits_relabel]
  rintro ⟨_, ⟨i, hi, rfl⟩, j, hj, e⟩
  exact ⟨i, hi, w.injective e ▸ hj⟩

def Gate.inv : Gate kind ι → Gate kind ι
  | .gate g => .gate (g.inv (invertibleGates_gatesOn 3))
  | .query a w => .query a w

/-! ## The operator of a list of gates -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- One list of at most `s` gates in `d` layers applies `U o` when the oracles are `o`. -/
def Runs (kind : N → OracleKind) (U : Tables kind → Op (ι → Bool)) (s d : ℕ) : Prop :=
  ∃ C : List (Gate kind ι), (C.map Gate.size).sum ≤ s ∧ FitsInLayers C d ∧ ∀ o, QOracleCircuit.op C (oracles o) = U o

namespace Runs
variable {U U' : Tables kind → Op (ι → Bool)} {V : Tables kind → Op (κ → Bool)} {s s' d d' : ℕ}

theorem congr (h : Runs kind U s d) (e : ∀ o, U o = U' o) : Runs kind U' s d := funext e ▸ h

theorem mono (h : Runs kind U s d) (hs : s ≤ s') (hd : d ≤ d') : Runs kind U s' d' :=
  h.imp fun _ h => ⟨h.1.trans hs, h.2.1.mono hd, h.2.2⟩

theorem isUnitary (h : Runs kind U s d) (o : Tables kind) : IsUnitary (U o) :=
  let ⟨C, _, _, op⟩ := h
  op o ▸ QOracleCircuit.isUnitary_op (invertibleGates_gatesOn 3).unitary (fun a => (oracles_involution o a).1) C

theorem one : Runs kind (fun _ => (1 : Op (ι → Bool))) s d := ⟨[], s.zero_le, .nil, fun _ => rfl⟩

theorem gate {k : ℕ} (small : k ≤ 3) {M : Op (Fin k → Bool)} (h : IsUnitary M) : Runs kind (fun _ => M) 1 1 :=
  ⟨[.gate ⟨⟨k, M⟩, ⟨small, h⟩, .refl _⟩], le_rfl, .single _, fun _ => (Matrix.one_mul _).trans (onWires_refl M)⟩

theorem mul (h : Runs kind U s d) (h' : Runs kind U' s' d') : Runs kind (fun o => U o * U' o) (s + s') (d + d') := by
  obtain ⟨C, size, depth, op⟩ := h
  obtain ⟨C', size', depth', op'⟩ := h'
  exact ⟨C' ++ C, by rw [List.map_append, List.sum_append]; omega, (depth'.append depth).mono (add_comm d' d).le,
    fun o => by rw [QOracleCircuit.op_append, op, op']⟩

protected theorem onWires (h : Runs kind U s d) (w : ι ↪ κ) : Runs kind (fun o => onWires w (U o)) s d :=
  let ⟨C, size, depth, op⟩ := h
  ⟨QOracleCircuit.relabel C w, by rwa [size_relabel], depth.relabel w, fun o => by rw [QOracleCircuit.op_relabel, op]⟩

theorem reindex (h : Runs kind U s d) (e : ι ≃ κ) : Runs kind (fun o => (U o).submatrix (· ∘ e) (· ∘ e)) s d :=
  (h.onWires e.toEmbedding).congr fun _ => Matrix.ext (onWires_equiv_apply _ e)

/-- The same circuit, querying the oracle `f a` in place of `a`. -/
theorem rename {M : Type} (f : M → N) {U : Tables (fun a => kind (f a)) → Op (ι → Bool)} (h : Runs _ U s d) :
    Runs kind (fun o => U fun a => o (f a)) s d := by
  obtain ⟨C, size, depth, op⟩ := h
  let renamed : Gate (fun a => kind (f a)) ι → Gate kind ι := fun | .gate g => .gate g | .query a w => .query (f a) w
  refine ⟨C.map renamed, ?_, depth.map (fun g => by cases g <;> rfl) fun g g' => ?_, fun o => ?_⟩
  · rwa [size_map C fun g => by cases g <;> rfl]
  · cases g <;> cases g' <;> exact id
  · simp only [← op]
    clear size depth op
    induction C with
    | nil => rfl
    | cons g C ih => cases g <;> exact congrArg (· * _) ih

theorem conjTranspose (h : Runs kind U s d) : Runs kind (fun o => (U o)ᴴ) s d := by
  obtain ⟨C, size, depth, op⟩ := h
  refine ⟨(C.map Gate.inv).reverse, ?_, .reverse (depth.map (fun g => by cases g <;> rfl) fun g g' => ?_), fun o => ?_⟩
  · rwa [List.map_reverse, List.sum_reverse, size_map C fun g => by cases g <;> rfl]
  · cases g <;> cases g' <;> exact id
  · simp only [← op]
    clear size depth op
    induction C with
    | nil => simp [QOracleCircuit.op]
    | cons g C ih =>
      rw [List.map_cons, List.reverse_cons, QOracleCircuit.op_append, ih]
      cases g <;> simp [QOracleCircuit.op, Gate.inv, PlacedGate.op_inv, conjTranspose_onWires, (oracles_involution o _).2]

/-- Two circuits side by side. -/
theorem sum (hU : Runs kind U s d) (hV : Runs kind V s' d) :
    Runs kind (fun o => of fun y x : ι ⊕ κ → Bool => U o (y ∘ .inl) (x ∘ .inl) * V o (y ∘ .inr) (x ∘ .inr)) (s + s') d := by
  obtain ⟨C, size, depth, op⟩ := hU
  obtain ⟨D, size', depth', op'⟩ := hV
  refine ⟨QOracleCircuit.relabel C .inl ++ QOracleCircuit.relabel D .inr, ?_,
    (depth.relabel _).append_of_disjoint (depth'.relabel _) ?_, fun o => ext_ket fun x => ?_⟩
  · rw [List.map_append, List.sum_append, size_relabel, size_relabel]; omega
  · refine List.forall_mem_map.2 fun g _ => List.forall_mem_map.2 fun g' _ => ?_
    rw [Gate.Overlaps, Gate.qubits_relabel, Gate.qubits_relabel]
    rintro ⟨_, ⟨i, -, rfl⟩, j, -, e⟩
    exact Sum.inr_ne_inl e
  · rw [QOracleCircuit.op_append, QOracleCircuit.op_relabel, QOracleCircuit.op_relabel, op, op', ← mulVec_mulVec,
      mulVec_ket (of _), ← Sum.elim_comp_inl_inr x, ← sideBySide_ket, onWires_inl_sideBySide, onWires_inr_sideBySide,
      mulVec_ket, mulVec_ket]
    rfl

/-- Any number of circuits side by side. -/
theorem sigma {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [DecidableEq (Σ j, ι j)]
    {U : ∀ j, Tables kind → Op (ι j → Bool)} {s : J → ℕ} (h : ∀ j, Runs kind (U j) (s j) d) :
    Runs kind (fun o => of fun y x : (Σ j, ι j) → Bool => ∏ j, U j o (y ⟨j, ·⟩) (x ⟨j, ·⟩)) (∑ j, s j) d := by
  classical
  revert J
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro J J' _ e ih ι _ _ _ U s h
    let _ := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp]
    exact ((ih fun j => h (e j)).reindex (Equiv.sigmaCongrLeft e)).congr fun o => Matrix.ext fun y x =>
      e.prod_comp fun j => U j o (y ⟨j, ·⟩) (x ⟨j, ·⟩)
  · intro ι _ _ _ U s _
    refine one.congr fun o => Matrix.ext fun y x => ?_
    obtain rfl : y = x := funext fun p => p.1.elim
    simp
  · intro J _ ih ι _ _ _ U s h
    let e : ι none ⊕ (Σ j, ι (some j)) ≃ Σ j, ι j :=
      { toFun := Sum.elim (⟨none, ·⟩) fun p => ⟨some p.1, p.2⟩
        invFun := fun | ⟨none, i⟩ => .inl i | ⟨some j, i⟩ => .inr ⟨j, i⟩
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
    refine ((((h none).sum (ih fun j => h (some j))).reindex e).congr fun o => Matrix.ext fun y x => ?_).mono ?_ le_rfl
    · exact (Fintype.prod_option fun j => U j o (y ⟨j, ·⟩) (x ⟨j, ·⟩)).symm
    · rw [Fintype.sum_option]

end Runs
end AddingPhases
