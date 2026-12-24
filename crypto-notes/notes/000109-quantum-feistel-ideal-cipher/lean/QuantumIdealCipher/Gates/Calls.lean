import QuantumIdealCipher.Gates.EfficientOperators

/-! # A circuit that is called on somebody else's register

Not every string of bits stands for a query, since the number of a round is one bit out of `r`. A simulator's circuit
must turn queries into queries whatever its own qubits hold, and not only when its ancillas are clean. So it never
writes to the first `fixed` bits of the caller's register. It copies them, moves the other bits to its own qubits, works
there, and moves them back (`Code.called`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker
variable {Q R M M' : Type} [Layout Q] [Layout R] {fixed o m N : ℕ} {O : QGate}

/-! ## The first bits of a register -/

/-- Two strings have the same first `fixed` bits. -/
def SameStart (fixed : ℕ) (y x : Fin N → Bool) : Prop := ∀ i : Fin N, i.val < fixed → y i = x i

theorem sameStart_append {y x : Fin o → Bool} {y' x' : Fin m → Bool} :
    SameStart fixed (Fin.append y y') (Fin.append x x') ↔ SameStart fixed y x ∧ SameStart (fixed - o) y' x' := by
  simp [SameStart, Fin.forall_fin_add, Nat.lt_sub_iff_add_lt']

theorem SameStart.prod {p q : Q × R} (fst : SameStart fixed (Layout.bits p.1) (Layout.bits q.1))
    (snd : SameStart (fixed - width Q) (Layout.bits p.2) (Layout.bits q.2)) :
    SameStart fixed (Layout.bits p) (Layout.bits q) :=
  sameStart_append.2 ⟨fst, snd⟩

theorem SameStart.of_fst {p q : Q × R} (le : fixed ≤ width Q)
    (h : SameStart fixed (Layout.bits p.1) (Layout.bits q.1)) : SameStart fixed (Layout.bits p) (Layout.bits q) :=
  h.prod fun _ _ => by omega

theorem SameStart.of_eq {p q : Q} (h : p = q) : SameStart fixed (Layout.bits p) (Layout.bits q) := h ▸ fun _ _ => rfl

/-- The operator only reads the first `fixed` bits of the caller's register. -/
def KeepsStart (fixed : ℕ) (U : Matrix (Q × M') (Q × M) ℂ) : Prop :=
  ∀ y x, U y x ≠ 0 → SameStart fixed (Layout.bits y.1) (Layout.bits x.1)

theorem KeepsStart.zero {U : Matrix (Q × M') (Q × M) ℂ} : KeepsStart 0 U := fun _ _ _ => nofun

/-- After the first `fixed` bits of a value, any bits may follow. -/
def FreeFrom (Q : Type) [Layout Q] (fixed : ℕ) : Prop :=
  ∀ (q : Q) y, SameStart fixed y (Layout.bits q) → ∃ p : Q, Layout.bits p = y

theorem FreeFrom.of_width (h : width Q ≤ fixed) : FreeFrom Q fixed :=
  fun q _ same => ⟨q, funext fun i => (same i (i.2.trans_le h)).symm⟩

theorem exists_word_bits {n : ℕ} (y : Fin n → Bool) : ∃ x : Word n, Layout.bits x = y :=
  have bit : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
  ⟨fun i => if y i then 1 else 0, funext fun i => bit (y i)⟩

theorem FreeFrom.word {n : ℕ} : FreeFrom (Word n) fixed := fun _ y _ => exists_word_bits y

theorem FreeFrom.prod (h : FreeFrom Q fixed) (h' : FreeFrom R (fixed - width Q)) : FreeFrom (Q × R) fixed := by
  intro q y same
  obtain ⟨u, v, rfl⟩ : ∃ u v, Fin.append (m := width Q) (n := width R) u v = y := ⟨_, _, Fin.append_castAdd_natAdd⟩
  obtain ⟨p, rfl⟩ := h _ _ (sameStart_append.1 same).1
  obtain ⟨r, rfl⟩ := h' _ _ (sameStart_append.1 same).2
  exact ⟨(p, r), rfl⟩

/-! ## The circuit -/

/-- Copies the first `o` bits to the next `o`, and erases all but the first `fixed` of them. -/
def takeIn (fixed o : ℕ) : List Flip :=
  copyBits (fun k : Fin o => k.val) o ++ copyBits (fun k : Fin (o - fixed) => o + fixed + k.val) fixed

/-- Runs `code` on a copy of the first `o` bits, and brings the result back. -/
def Code.called (code : Code) (fixed o : ℕ) : Code :=
  .ofFlips (takeIn fixed o) ++ code.shift o ++ .ofFlips (takeIn fixed o).reverse

@[simp] theorem Code.queries_called (code : Code) (fixed o : ℕ) : (code.called fixed o).queries = code.queries := by
  simp [called]

theorem Code.Uses.called {code : Code} (h : code.Uses 4) (fixed o : ℕ) : (code.called fixed o).Uses 4 :=
  ((uses_ofFlips.mono (by decide)).append (h.shift o)).append (uses_ofFlips.mono (by decide))

@[ptime] theorem ptime_called {α : Type} {e : α → Complexity.Tree} {code : α → Code} {fixed o : α → ℕ}
    (hc : PTime e code) (hf : PTime e fixed) (ho : PTime e o) : PTime e fun a => (code a).called (fixed a) (o a) := by
  have : PTime e fun a => takeIn (fixed a) (o a) := by
    unfold takeIn copyBits
    ptime
  unfold Code.called Code.shift
  ptime

/-- The bits that stay behind in the caller's register. -/
def leftBehind (fixed : ℕ) (u : Fin o → Bool) : Fin o → Bool := fun i => if i.val < fixed then u i else false

theorem append_inj_iff {u u' : Fin o → Bool} {v v' : Fin m → Bool} :
    Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' :=
  ((Fin.appendEquiv o m).apply_eq_iff_eq (x := (u, v)) (y := (u', v'))).trans Prod.mk_inj

theorem onWires_natAdd_append (A : Op (Fin m → Bool)) (u u' : Fin o → Bool) (v v' : Fin m → Bool) :
    onWires (Fin.natAddEmb o) A (Fin.append u v) (Fin.append u' v') = (if u = u' then 1 else 0) * A v v' := by
  have outside (i : Fin o) (j : Fin m) : Fin.natAdd o j ≠ Fin.castAdd m i :=
    Fin.ne_of_val_ne (show o + j.val ≠ i.val by omega)
  simp [onWires, Fin.forall_fin_add, outside, funext_iff, Function.comp_def]

section
variable (le : fixed ≤ o)
include le

/-- The effect of `takeIn` on the caller's bits `u`, followed by `o` zeros and the memory `l`. -/
theorem flips_takeIn (u : Fin o → Bool) (l : List Bool) : ∃ z,
    qubits (o + m) z = Fin.append u (pad m (List.replicate o false ++ l)) ∧
    qubits (o + m) (flips (takeIn fixed o) z) = Fin.append (leftBehind fixed u) (pad m (List.ofFn u ++ l)) := by
  let x := bitRow (List.ofFn u)
  let z (i : ℕ) : F2 := if i < o then x i else if i < o + o then 0 else bitRow l (i - o - o)
  let copy (i : ℕ) : F2 := if o ≤ i ∧ i < o + o then x (i - o) else 0
  let moved (i : ℕ) : F2 := if fixed ≤ i ∧ i < o then x i else 0
  have copies : flips (copyBits (fun k : Fin o => k.val) o) z = z + copy :=
    flips_copyBits (fun _ => by omega) (by simp [z, copy]) fun _ _ => ite_eq_right (by omega)
  have erases :
      flips (copyBits (fun k : Fin (o - fixed) => o + fixed + k.val) fixed) (z + copy) = z + copy + moved := by
    refine flips_copyBits (fun _ => by omega) (fun k => ?_) fun _ _ => ite_eq_right (by omega)
    simp only [Pi.add_apply, z, copy, moved]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), zero_add]
    exact congrArg x (by omega)
  use z
  rw [takeIn, flips_append, copies, erases, funext_iff, funext_iff, Fin.forall_fin_add, Fin.forall_fin_add]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
  · simp [qubits, z, x, decide_bitRow]
  · by_cases h : i.val < o <;> simp [qubits, z, decide_bitRow, pad_append, h]
  · rcases lt_or_ge i.val fixed with h | h
    · simp [qubits, z, x, copy, moved, decide_bitRow, leftBehind, h, h.not_ge, i.2.not_ge]
    · simp [qubits, z, copy, moved, leftBehind, h, h.not_gt, i.2.not_ge, ZModModule.add_self]
  · by_cases h : i.val < o <;> simp [qubits, z, x, copy, moved, decide_bitRow, pad_append, h]

variable (room : o ≤ m)
include room

theorem valid_takeIn : ∀ g ∈ takeIn fixed o, g.Valid (o + m) := by
  refine List.forall_mem_append.2 ⟨?_, ?_⟩
  all_goals exact valid_copyBits (fun _ => by omega) (fun _ => by omega) (by omega)

/-- No gate of the called circuit changes the first bits, whatever the other qubits hold. -/
theorem Code.sameStart_called (code : Code) :
    ∀ y x, (code.called fixed o).matrix O (o + m) y x ≠ 0 → SameStart fixed y x := by
  let Keeps (A : Op (Fin (o + m) → Bool)) := ∀ y x, A y x ≠ 0 → SameStart fixed y x
  have mul {A B} (hA : Keeps A) (hB : Keeps B) : Keeps (A * B) := fun y x ne i hi =>
    let ⟨z, _, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    (hA y z (left_ne_zero_of_mul ne) i hi).trans (hB z x (right_ne_zero_of_mul ne) i hi)
  have targets : ∀ g ∈ takeIn fixed o, fixed ≤ g.1 :=
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => by omega, List.forall_mem_map.2 fun _ _ => by omega⟩
  have moving (l : List Flip) (sub : ∀ g ∈ l, g ∈ takeIn fixed o) : Keeps ((ofFlips l).matrix O (o + m)) := by
    intro y x ne i hi
    obtain ⟨z, rfl⟩ := exists_qubits x
    have column := matrix_ofFlips (O := O) (fun g hg => valid_takeIn le room g (sub g hg)) id
    rw [mul_basisMap] at column
    obtain rfl : y = qubits _ (flips l z) := not_not.1 fun h => ne ((congrFun₂ column y z).trans (ite_eq_right h))
    exact congrArg (fun c : F2 => decide (c = 1)) (flips_of_ne fun g hg => (hi.trans_le (targets g (sub g hg))).ne')
  have working : Keeps (onWires (Fin.natAddEmb o) (code.matrix O m)) := fun y x ne i hi =>
    not_not.1 (mt (onWires_of_not_agree _ _) ne) i fun ⟨j, same⟩ =>
      absurd (congrArg Fin.val same) (show o + j.val ≠ i.val by omega)
  rw [called, matrix_append, matrix_append, matrix_shift]
  exact mul (moving _ fun _ => List.mem_reverse.1) (mul working (moving _ fun _ => id))

/-- On strings of bits, the called circuit does what `code` does, if the memory is written behind `o` clean qubits. -/
theorem Code.Carries.matrix_called [Fintype M] [Fintype M'] {code : Code} {u : M → Fin o → Bool}
    {u' : M' → Fin o → Bool} {l : M → List Bool} {l' : M' → List Bool} {U : Matrix M' M ℂ}
    (h : code.Carries O m (fun p => List.ofFn (u p) ++ l p) (fun p => List.ofFn (u' p) ++ l' p) U)
    (keeps : ∀ p' p, U p' p ≠ 0 → SameStart fixed (u' p') (u p)) :
    (code.called fixed o).matrix O _ * basisMap (fun p => Fin.append (u p) (pad m (List.replicate o false ++ l p))) =
      basisMap (fun p => Fin.append (u' p) (pad m (List.replicate o false ++ l' p))) * U := by
  have valid := valid_takeIn le room
  choose z before taken using fun p => flips_takeIn (m := m) le (u p) (l p)
  choose z' after taken' using fun p => flips_takeIn (m := m) le (u' p) (l' p)
  have enters := matrix_ofFlips (O := O) valid z
  have leaves := matrix_ofFlips (O := O) (fun g hg => valid g (List.mem_reverse.1 hg)) fun p =>
    flips (takeIn fixed o) (z' p)
  simp only [before, taken] at enters
  simp only [flips_reverse valid, after, taken'] at leaves
  rw [called, matrix_append, matrix_append, matrix_shift, Matrix.mul_assoc, Matrix.mul_assoc, enters, ← leaves,
    Matrix.mul_assoc]
  -- In between, `code` acts on the copy. The bits left behind are the same before and after, since `U` keeps them.
  refine congrArg _ (Matrix.ext fun y p => ?_)
  obtain ⟨v, w, rfl⟩ : ∃ v w, Fin.append v w = y := ⟨_, _, Fin.append_castAdd_natAdd⟩
  have entry := congrFun₂ h w p
  rw [mul_basisMap, submatrix_apply, id] at entry ⊢
  rw [onWires_natAdd_append, entry, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  by_cases zero : U p' p = 0
  · simp [zero]
  have same : leftBehind fixed (u' p') = leftBehind fixed (u p) :=
    funext fun i => if_ctx_congr Iff.rfl (keeps p' p zero i) fun _ => rfl
  by_cases left : v = leftBehind fixed (u p) <;> simp [basisMap_apply, append_inj_iff, same, left]

end

/-! ## The called circuit on the caller's register -/

section Layouts
variable {α : Type} (e : α → Complexity.Tree) (Q X Y : α → Type) [∀ a, Coded (Q a)] [∀ a, Layout (Q a)]
  [∀ a, Layout (X a)] [∀ a, Layout (Y a)]

/-- The layouts suit a simulator that is called on the register `Q` and queries a function from `X` to `Y`. Only the
first `fixed` bits of `Q` can fail to make sense. -/
structure CallLayout (fixed : α → ℕ) : Prop where
  caller : PLayout e Q
  query_injective : ∀ a, Function.Injective (Layout.bits (α := X a × Y a))
  ptime_fixed : PTime e fixed
  fixed_le : ∀ a, fixed a ≤ width (Q a)
  free : ∀ a, FreeFrom (Q a) (fixed a)

variable {e Q X Y}

theorem CallLayout.of_surjective (caller : PLayout e Q) (onto : ∀ a, Function.Surjective (Layout.bits (α := Q a)))
    (injective : ∀ a, Function.Injective (Layout.bits (α := X a × Y a))) : CallLayout e Q X Y fun _ => 0 :=
  ⟨caller, injective, .const 0, fun _ => Nat.zero_le _, fun a _ y _ => onto a y⟩

variable {fixed : α → ℕ} (layout : CallLayout e Q X Y fixed) {a : α}
include layout

theorem CallLayout.bits_injective : Function.Injective (Layout.bits (α := Q a × (Fin m → Bool))) := fun _ _ same =>
  Prod.ext (layout.caller.injective a (append_inj_iff.1 same).1) (append_inj_iff.1 same).2

variable [∀ a, Fintype (Q a)] [∀ a, AddCommGroup (Y a)] (room : width (Q a) ≤ m) (code : Code) (f : X a → Y a)
include room

/-- The called circuit takes values of the caller's register to values. -/
theorem CallLayout.matrix_called :
    (code.called (fixed a) (width (Q a))).matrix (queryGate f) _ * basisMap Layout.bits =
      basisMap Layout.bits * ((code.called (fixed a) (width (Q a))).op f : Op (Q a × (Fin m → Bool))) :=
  have free : FreeFrom (Q a × (Fin m → Bool)) (fixed a) := (layout.free a).prod fun _ y _ => ⟨y, rfl⟩
  mul_basisMap_eq layout.bits_injective (fun _ _ => rfl) fun y x ne =>
    free x y (code.sameStart_called (layout.fixed_le a) room _ _ ne)

variable [∀ a, DecidableEq (Q a)]

/-- So it is unitary on the caller's register and its own qubits. -/
theorem CallLayout.isUnitary_called :
    IsUnitary ((code.called (fixed a) (width (Q a))).op f : Op (Q a × (Fin m → Bool))) := by
  have bits := isIsometry_basisMap (layout.bits_injective (a := a) (m := m))
  have unitary := (Code.isUnitary_matrix (isUnitary_queryGate (layout.query_injective a) f)
    (code.called (fixed a) (width (Q a)))).mul bits
  rwa [layout.matrix_called room, IsIsometry, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (basisMap _), bits, Matrix.one_mul] at unitary

variable {code f} in
/-- **The called circuit** applies `U` to the caller's register and to a memory that is written behind `width Q` clean
qubits. -/
theorem CallLayout.op_called [Fintype M] [Fintype M'] {inp : M → List Bool} {out : M' → List Bool} {U}
    (h : code.Carries (queryGate f) m (fun p : Q a × M => List.ofFn (Layout.bits p.1) ++ inp p.2)
      (fun p : Q a × M' => List.ofFn (Layout.bits p.1) ++ out p.2) U) (keeps : KeepsStart (fixed a) U) :
    (code.called (fixed a) (width (Q a))).op f *
        (1 : Op (Q a)) ⊗ₖ basisMap (fun z => pad m (List.replicate (width (Q a)) false ++ inp z)) =
      (1 : Op (Q a)) ⊗ₖ basisMap (fun z => pad m (List.replicate (width (Q a)) false ++ out z)) * U := by
  have cancel {A B : Matrix (Q a × (Fin m → Bool)) (Q a × M) ℂ}
      (same : basisMap Layout.bits * A = basisMap Layout.bits * B) : A = B := by
    rw [← Matrix.one_mul A, ← Matrix.one_mul B, ← isIsometry_basisMap layout.bits_injective, Matrix.mul_assoc,
      Matrix.mul_assoc, same]
  apply cancel
  rw [beside_basisMap, beside_basisMap, ← Matrix.mul_assoc, ← layout.matrix_called room, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ U, basisMap_mul_basisMap, basisMap_mul_basisMap]
  exact h.matrix_called (layout.fixed_le a) room keeps

end Layouts
end QuantumIdealCipher
