import QuantumIdealCipher.Equivalence.PlainModels

/-! # A simulator for queries that are written in another way

It rewrites the query, calls the given simulator, and undoes the rewriting. The rewriting is a bijection, which may
involve a small memory of its own. So whatever the given simulator does, it only ever sees well-formed queries. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker

section
variable {Q Q' R M N : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype R] [DecidableEq R]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] (e : Q × M ≃ Q' × N) (blank : M)

/-- The operator `U` on a query and a memory, behind the rewriting `e`. -/
def behind {T : Type} (U : Op (Q' × T)) : Op ((Q × M) × T) :=
  (onOuter U).submatrix (e.prodCongr (.refl T)) (e.prodCongr (.refl T))

omit [DecidableEq Q] [DecidableEq Q'] [DecidableEq M] in
theorem actsOn_behind {T : Type} [Fintype T] (U : Op (Q' × T)) (rest : N) :
    ActsOn (behind e U) (fun p => (e.symm (p.1, rest), p.2)) U :=
  ((ActsOn.reindex (onOuter U) (e.prodCongr (.refl T))).trans (.onOuter U rest) :)

/-- The oracle `Z` behind the rewriting `e`, whose own memory starts at `blank`. -/
@[reducible] def rewritten (Z : StatefulOracle Q') : StatefulOracle Q :=
  layered Z (ket blank) fun j => behind e (Z.call j)

theorem isValid_rewritten {Z : StatefulOracle Q'} (valid : Z.IsValid) : (rewritten e blank Z).IsValid :=
  isValid_layered valid (isState_ket _) fun j => isUnitary_reindex (valid.call_isUnitary j).onOuter _

/-- The distinguisher can do the rewriting herself. -/
theorem exists_rewriting [Nonempty Q'] (D : QueryAlgorithm (Q ⊕ R) Bool) :
    ∃ D' : QueryAlgorithm (Q' ⊕ R) Bool, D'.queries = D.queries ∧ ∀ (Z : StatefulOracle Q') (O), Z.IsValid →
      IsUnitary O → measuredAcceptance D' Z O = measuredAcceptance D (rewritten e blank Z) O := by
  obtain ⟨D', queries, same⟩ := exists_inlined (K := {Z : StatefulOracle Q' // Z.IsValid} × {O : Op R // IsUnitary O})
    (S := (·.1.1)) (O := (·.2.1)) (n := 1) (·.1.2) (·.2.2) D (isState_ket blank) (fun k j => behind e (k.1.1.call j))
    (·.2.1) id rfl (left := fun j _ => Performs.call.place e.symm fun k => actsOn_behind e (k.1.1.call j))
    (right := fun _ => .ask)
  exact ⟨D', queries.trans (mul_one _), fun Z O valid unitary => same (⟨Z, valid⟩, ⟨O, unitary⟩)⟩

/-- If a classical oracle `f` amounts to `g` behind the rewriting, then the memory stays blank. -/
theorem acceptance_rewritten_basisMap {f : Q' → Q'} {g : Q → Q} (hf : IsUnitary (basisMap f))
    (hg : IsUnitary (basisMap g)) (commutes : ∀ x, e (g x, blank) = (f (e (x, blank)).1, (e (x, blank)).2))
    (D : QueryAlgorithm (Q ⊕ R) Bool) {O : Op R} (unitary : IsUnitary O) :
    measuredAcceptance D (rewritten e blank (memoryless (basisMap f))) O =
      measuredAcceptance D (memoryless (basisMap g)) O := by
  have valid := isValid_rewritten e blank (isValid_memoryless hf)
  refine measuredAcceptance_of_actsOn D (isValid_memoryless hg) valid unitary (ι := (blank, ·)) (fun _ _ _ => rfl)
    (by simp) fun j _ => ?_
  refine .of_entries (Function.injective_id.prodMap fun _ _ _ => rfl) (valid.call_isUnitary j)
    ((isValid_memoryless hg).call_isUnitary j) fun a b => ?_
  have same : a.1 = g b.1 ↔ e (a.1, blank) = e (g b.1, blank) := by simp
  rw [commutes, Prod.ext_iff, and_comm] at same
  simp [behind, onOuter, basisMap_apply, same, ite_and]

/-! ## The circuit -/

theorem Code.Carries.mulVec {code : Code} {O : QGate} {size : ℕ} {inp out : Q → List Bool}
    (h : code.Carries O size inp out 1) (unitary : IsUnitary O.matrix) (ψ z) :
    (code.matrix O size *ᵥ ψ) (pad size (out z)) = ψ (pad size (inp z)) := by
  have column := congrArg (· *ᵥ ket z) h
  simp only [Matrix.mul_one, ← mulVec_mulVec, basisMap_mulVec_ket] at column
  rw [← braket_ket_left _ (_ *ᵥ ψ), ← column, (code.isUnitary_matrix unitary).braket_mulVec, braket_ket_left]

/-- One query on the first `k` qubits, between two circuits on `size` qubits. -/
def Code.around (there back : Code) (k size : ℕ) : Code := there.trim size ++ (none, List.range k) :: back.trim size

variable {there back : Code} {k size : ℕ}

theorem Code.silent_trim (silent : there.queries = 0) : ∀ g ∈ there.trim size, g.1 ≠ none := fun g mem => by
  simpa using List.countP_eq_zero.1 silent g (List.mem_of_mem_filter mem)

theorem Code.below_around (room : k ≤ size) : (around there back k size).Below size :=
  List.forall_mem_append.2 ⟨below_trim _ _,
    List.forall_mem_cons.2 ⟨fun _ mem => (List.mem_range.1 mem).trans_le room, below_trim _ _⟩⟩

theorem Code.tidy_around (silent : there.queries = 0) (silent' : back.queries = 0) :
    (around there back k size).Tidy k :=
  List.forall_mem_append.2 ⟨fun g mem query => (silent_trim silent g mem query).elim,
    List.forall_mem_cons.2
      ⟨fun _ => ⟨List.length_range, List.nodup_range⟩, fun g mem query => (silent_trim silent' g mem query).elim⟩⟩

/-- If the two circuits do and undo the rewriting, the query between them is made behind it. -/
theorem Code.actsOn_around {T : Type} [Fintype T] [DecidableEq T] {O : QGate} (unitary : IsUnitary O.matrix)
    (room : k ≤ size) (silent : there.queries = 0) (silent' : back.queries = 0) {inp : Q × M → List Bool}
    {bits : Q' → Fin k → Bool} {tail : N → List Bool}
    (does : there.Carries O size inp (fun z => List.ofFn (bits (e z).1) ++ tail (e z).2) 1)
    (undoes : back.Carries O size (fun z => List.ofFn (bits (e z).1) ++ tail (e z).2) inp 1)
    {U : Op ((Fin k → Bool) × T)} {V : Op (Q' × T)} (acts : ActsOn U (Prod.map bits id) V) :
    ActsOn ((around there back k size).withMemory size (fun _ => U) 0) (fun p => (pad size (inp p.1), p.2))
      (behind e V) := by
  have wires : ∃ w : Fin k ↪ Fin size, List.range k = _ :=
    exists_wires_iff.2 ⟨⟨List.length_range, List.nodup_range⟩, fun _ mem => (List.mem_range.1 mem).trans_le room⟩
  have first (i) : (wires.choose i).val = i := by simpa using (congrArg (·[i.val]?) wires.choose_spec).symm
  rw [around, withMemory_append O _ (silent_trim silent), withMemory, dite_eq_left wires, ← List.append_nil (back.trim _),
    withMemory_append O _ (silent_trim silent'), withMemory, Matrix.one_mul, matrix_trim, matrix_trim]
  generalize wires.choose = w at first
  have placed (l v) : overwrite w v (pad size (List.ofFn (fun _ : Fin k => false) ++ l)) = pad size (.ofFn v ++ l) := by
    refine ((eq_overwrite_iff ..).2 ⟨fun i outside => ?_, funext fun i => by simp [pad_append, first]⟩).symm
    have late : ¬ i.val < k := fun lt => outside ⟨⟨i, lt⟩, Fin.ext (first _)⟩
    simp [pad_append, late]
  rintro ψ ⟨z, μ⟩
  obtain ⟨⟨x, rest⟩, rfl⟩ := e.symm.surjective z
  have query := (actsOn_onWiresWith w U (pad size (List.ofFn (fun _ : Fin k => false) ++ tail rest))).trans acts
  simp only [placed] at query
  rw [← mulVec_mulVec, ← mulVec_mulVec, kronecker_one_mulVec, undoes.mulVec unitary, e.apply_symm_apply]
  refine (query _ (x, μ)).trans (.trans ?_ (actsOn_behind e V rest _ (x, μ)).symm)
  refine congrFun (congrArg _ (funext fun p => ?_)) _
  rw [kronecker_one_mulVec]
  simpa using does.mulVec unitary (fun y => ψ (y, p.2)) (e.symm (p.1, rest))

/-- A finite type can be written on qubits in such a way that a given value is written as zeros. -/
theorem exists_format [Coded M] : ∃ store : M → List Bool, Format enc (fun _ : ℕ => store) ∧
    ∀ size ≥ Fintype.card M, (pad size ∘ store).Injective ∧ pad size (store blank) = fun _ => false := by
  let number := Fintype.equivFin M
  let : Layout M := ⟨Fintype.card M, fun a j => a ≠ blank ∧ number a = j⟩
  have injective : Function.Injective (Layout.bits (α := M)) := fun a b same => by
    have marks (j) : a ≠ blank ∧ number a = j ↔ b ≠ blank ∧ number b = j := decide_eq_decide.1 (congrFun same j)
    have := marks (number a)
    have := marks (number b)
    simp only [number.injective.eq_iff] at *
    grind
  have layout : PLayout enc fun _ : ℕ => M :=
    .of_listed (.const _) (.const _) (.of_finite fun a : M => List.ofFn (Layout.bits a)) fun _ => injective
  refine ⟨_, layout.format, fun size room => ⟨fun a b same => injective (funext fun j => ?_), funext fun j => ?_⟩⟩
  · simpa [pad, show j.val < width M from j.2] using congrFun same (j.castLE room)
  · simp [pad, List.getElem?_ofFn, Layout.bits, this, List.getElem?_replicate]
    split_ifs <;> rfl

/-! ## The simulator -/

variable [Layout Q] [Layout Q']

/-- On the caller's register and `m` more qubits, the circuit `there` does the rewriting and `back` undoes it. Before it
the memory is written as `store` says, and after it the rest is written as `tail` says. -/
structure Rewrites (O : QGate) (there back : Code) (m : ℕ) (store : M → List Bool) (tail : N → List Bool) : Prop where
  fits : width Q' ≤ width Q + m
  distinct : (pad m ∘ store).Injective
  zero : pad m (store blank) = fun _ => false
  silent : there.queries = 0
  silent' : back.queries = 0
  does : there.Carries O (width Q + m) (fun z : Q × M => List.ofFn (Layout.bits z.1) ++ store z.2)
    (fun z => List.ofFn (Layout.bits (e z).1) ++ tail (e z).2) 1
  undoes : back.Carries O (width Q + m) (fun z => List.ofFn (Layout.bits (e z).1) ++ tail (e z).2)
    (fun z : Q × M => List.ofFn (Layout.bits z.1) ++ store z.2) 1

/-- Each call runs `frame`, on the caller's `o` qubits, with a call of `S` in place of its query on `k` qubits. -/
def UniversalSimulator.framed (S : UniversalSimulator) (frame : Code) (o k : ℕ) : UniversalSimulator :=
  ⟨fun j => frame.subst o k (fun _ => S.call j) 0⟩

variable {e blank} in
/-- Between the two circuits, a simulator is behind the rewriting. -/
theorem Rewrites.acceptance_framed {X Y : Type} [Layout X] [Layout Y] [AddCommGroup Y] {f : X → Y} {m store tail}
    (h : Rewrites e blank (queryGate f) there back m store tail) (full : FullLayout (X × Y)) (fullQ : FullLayout Q)
    (layout : Function.Injective (Layout.bits (α := Q'))) (S : UniversalSimulator) (D : QueryAlgorithm (Q ⊕ R) Bool)
    (valid : (S.withOracle (Q := Q') D.queries f).IsValid) {O : Op R} (unitary : IsUnitary O) :
    measuredAcceptance D
        ((S.framed (.around there back (width Q') (width Q + m)) (width Q) (width Q')).withOracle D.queries f) O =
      measuredAcceptance D (rewritten e blank (S.withOracle D.queries f)) O := by
  set T := S.framed (.around there back (width Q') (width Q + m)) (width Q) (width Q')
  have gate := isUnitary_queryGate full.1 f
  -- The two memories are woven into that of the new simulator.
  obtain ⟨total, room, below⟩ := T.exists_below D.queries (width Q) (2 * (m + S.qubits D.queries))
  have injective := (Code.weave_injective room).comp (h.distinct.prodMap Function.injective_id)
  rw [T.acceptance_eq_withQubits full fullQ f le_rfl below unitary]
  refine measuredAcceptance_of_actsOn D (isValid_rewritten _ _ valid) (T.isValid_withQubits full fullQ f total) unitary
    injective (fun μ => ?_) fun j lt => ?_
  · refine .trans (ket_apply_congr (injective.eq_iff' ?_)) (congrFun (tensor_ket ..) μ).symm
    simp only [Function.comp_apply, Prod.map, h.zero]
    exact Code.weave_false
  have call : ActsOn ((S.call j).asOracle (queryGate f) (width Q') (S.qubits D.queries)) (Prod.map Layout.bits id)
      ((S.withOracle (Q := Q') D.queries f).call j) :=
    .of_entries (layout.prodMap Function.injective_id) (isUnitary_reindex (Code.isUnitary_matrix gate _) _)
      (valid.call_isUnitary j) fun a b => by simp only [ite_eq_left lt]; rfl
  have runs := (Code.actsOn_subst (O := queryGate f) (body := fun _ => S.call j) (j := 0) room
    (Code.below_around h.fits) (Code.tidy_around h.silent h.silent') fun _ _ => S.below lt (Nat.le_add_left ..)).trans
    (Code.actsOn_around e gate h.fits h.silent h.silent' h.does h.undoes call)
  refine ActsOn.of_submatrix (e := .ofBijective _ (fullQ.ancillas total))
    ((runs.trans (.submatrix _ (Equiv.prodAssoc ..).symm)).congr fun p => ?_)
  rw [pad_ofFn_append]
  exact Code.weave_append ..

end

variable {Q Q' : ℕ → Type} [∀ n, Coded (Q n)] [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)] [∀ n, Layout (Q n)]
  [∀ n, Coded (Q' n)] [∀ n, Fintype (Q' n)] [∀ n, DecidableEq (Q' n)] [∀ n, Layout (Q' n)]
  {M N : Type} [Coded M] [Fintype M] [DecidableEq M] [Coded N] [Fintype N] [DecidableEq N]

/-- An efficient simulator behind an efficient rewriting is an efficient simulator. -/
theorem UniversalSimulator.Generated.exists_rewritten {S : ℕ → UniversalSimulator} (generated : Generated S)
    (B : IdealModel) [B.OnStrings] (e : ∀ n, Q n × M ≃ Q' n × N) (blank : M) (efficient : PEmbedding enc fun n => e n)
    (hQ : IsString Q) (hQ' : PLayout enc Q') :
    ∃ T : ℕ → UniversalSimulator, Generated T ∧
      ∀ n (f : B.Point n → B.Answer n) (D : QueryAlgorithm (Q n ⊕ B.Query n) Bool),
        ((S n).withOracle (Q := Q' n) D.queries f).IsValid →
        measuredAcceptance D ((T n).withOracle D.queries f) (standardOracle f) =
          measuredAcceptance D (rewritten (e n) blank ((S n).withOracle D.queries f)) (standardOracle f) := by
  -- The rewriting is a change of format, so Bennett's method gives its circuits.
  obtain ⟨store, format, stores⟩ := exists_format blank
  have outside := hQ.playout.format.append format
  have inside := (hQ'.format.append (Stored.const N).format).comp efficient
  let O (n) (f : B.Point n → B.Answer n) := queryGate f
  obtain ⟨there, size, hthere, hsize, does⟩ := Written.recode (O := O) (quantum := True) outside inside
  obtain ⟨back, size', hback, hsize', undoes⟩ := Written.recode (O := O) (quantum := True) inside outside
  have widthQ := hQ.playout.width
  have widthQ' := hQ'.width
  obtain ⟨m, hm, large⟩ : ∃ m, PTime enc m ∧ ∀ n, m n = size n + size' n + width (Q' n) + Fintype.card M :=
    ⟨_, by ptime, fun _ => rfl⟩
  obtain ⟨frame, written, frame_eq⟩ : ∃ frame, PolyTime frame ∧
      ∀ n, frame n = Code.around (there n) (back n) (width (Q' n)) (width (Q n) + m n) :=
    ⟨_, PTime.polyTime (by polytime), fun _ => rfl⟩
  refine ⟨fun n => (S n).framed (frame n) (width (Q n)) (width (Q' n)), ?_, fun n f D valid => ?_⟩
  · unfold Generated at generated ⊢
    simp only [framed]
    polytime [widthQ.polyTime, widthQ'.polyTime]
  specialize large n
  obtain ⟨distinct, zero⟩ := stores (m n) (by omega)
  have rewrites : Rewrites (e n) blank (queryGate f) (there n) (back n) (m n) store encode :=
    ⟨by omega, distinct, zero, (does n).queries_eq, (undoes n).queries_eq, (does n).carries f _ (by omega),
      (undoes n).carries f _ (by omega)⟩
  dsimp only
  rw [frame_eq]
  exact rewrites.acceptance_framed (B.full n) (hQ.full n) (hQ'.injective n) (S n) D valid (isUnitary_standardOracle f)

end QuantumIdealCipher
