import QuantumOracleQueries.Background.Compiling.Gates
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Running a Boolean circuit on qubits

Each wire of the Boolean circuit gets a qubit of its own, and each gate adds its value to that qubit.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

/-! ## Flipping one bit -/

section
variable {Ω β : Type} [DecidableEq Ω]

/-- Flips the bit `t` of the strings that satisfy `p`. -/
def flipIf (t : Ω) (p : (Ω → Bool) → Bool) (z : Ω → Bool) : Ω → Bool := update z t (xor (z t) (p z))

/-- `DependsOn f {t}ᶜ` says that `f` ignores the bit `t`. -/
theorem apply_update_of_dependsOn {f : (Ω → Bool) → β} {t : Ω} (h : DependsOn f {t}ᶜ) (z : Ω → Bool) (b : Bool) :
    f (update z t b) = f z :=
  h fun _ other => update_of_ne other _ _

theorem flipIf_comp {t : Ω} {q : (Ω → Bool) → Bool} (h : DependsOn q {t}ᶜ) (p : (Ω → Bool) → Bool) :
    flipIf t q ∘ flipIf t p = flipIf t fun z => xor (p z) (q z) :=
  funext fun z => by simp [flipIf, apply_update_of_dependsOn h]

end

variable {α M : Type} [Coded M] {e : α → Tree} {O : M → QGate}
  {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)] {i j t : ∀ a, ι a}

/-- A NOT gate. -/
theorem Compiles.flip_always (hι : Listed e ι) (ht : PTime e t) :
    Compiles e (fun a => basisMap (flipIf (t a) fun _ => true)) O :=
  (Compiles.standardGate 0 hι (ht.cons .nil)).congr fun a => Eq.symm <|
    ((gateOn_ofFn .not (wire₁ (t a))).trans (onWires_not _)).trans (congrArg basisMap (funext fun z => by simp [flipIf]))

/-- A Toffoli gate, or a CNOT gate if the two controls are the same. -/
theorem Compiles.flip_and (hι : Listed e ι) (hi : PTime e i) (hj : PTime e j) (ht : PTime e t) (hit : ∀ a, i a ≠ t a)
    (hjt : ∀ a, j a ≠ t a) : Compiles e (fun a => basisMap (flipIf (t a) fun z => z (i a) && z (j a))) O := by
  refine (Compiles.ite (.eq hi hj) (.standardGate 1 hι (hj.cons (ht.cons .nil)))
    (.standardGate 2 hι (hi.cons (hj.cons (ht.cons .nil))))).congr fun a => Eq.symm ?_
  split_ifs with same
  · exact ((gateOn_ofFn .cnot (wire₂ _ _ (hjt a))).trans (onWires_cnot _)).trans
      (congrArg basisMap (funext fun z => by simp [flipIf, same]))
  · exact (gateOn_ofFn .toffoli (wire₃ _ _ _ same (hit a) (hjt a))).trans (onWires_toffoli _)

/-- Any function of two bits is a sum of at most four monomials. -/
theorem Compiles.flip_op {op : α → Bool → Bool → Bool} (hι : Listed e ι) (hop : PTime e op) (hi : PTime e i) (hj : PTime e j)
    (ht : PTime e t) (hit : ∀ a, i a ≠ t a) (hjt : ∀ a, j a ≠ t a) :
    Compiles e (fun a => basisMap (flipIf (t a) fun z => op a (z (i a)) (z (j a)))) O := by
  have add {p q : ∀ a, (ι a → Bool) → Bool} (hp : Compiles e (fun a => basisMap (flipIf (t a) (p a))) O)
      (coefficient : (Bool → Bool → Bool) → Bool) (hq : Compiles e (fun a => basisMap (flipIf (t a) (q a))) O)
      (ignores : ∀ a, DependsOn (q a) {t a}ᶜ) :
      Compiles e (fun a => basisMap (flipIf (t a) fun z => xor (p a z) (coefficient (op a) && q a z))) O := by
    refine (Compiles.ite (.of_finite (coefficient · = true) hop) (hq.mul hp) hp).congr fun a => ?_
    rw [basisMap_mul_basisMap, flipIf_comp (ignores a)]
    cases coefficient (op a) <;> simp
  have zero : Compiles e (fun a => basisMap (flipIf (t a) fun _ => false)) O :=
    (Compiles.one hι).congr fun a => (congrArg basisMap (funext fun z => by simp [flipIf])).trans basisMap_id
  have ignores {i j : ∀ a, ι a} (hi : ∀ a, i a ≠ t a) (hj : ∀ a, j a ≠ t a) (a : α) :
      DependsOn (fun z : ι a → Bool => z (i a) && z (j a)) {t a}ᶜ := fun _ _ same => congrArg₂ and (same _ (hi a)) (same _ (hj a))
  have constant := add zero (fun f => f false false) (.flip_always hι ht) fun _ _ _ _ => rfl
  have left := add constant (fun f => f false false ^^ f true false) (.flip_and hι hi hi ht hit hit) (ignores hit hit)
  have right := add left (fun f => f false false ^^ f false true) (.flip_and hι hj hj ht hjt hjt) (ignores hjt hjt)
  have both := add right (fun f => f false false ^^ f true false ^^ f false true ^^ f true true)
    (.flip_and hι hi hj ht hit hjt) (ignores hit hjt)
  refine both.congr fun a => congrArg (fun p => basisMap (flipIf (t a) p)) (funext fun z => ?_)
  cases z (i a) <;> cases z (j a) <;>
    cases op a false false <;> cases op a false true <;> cases op a true false <;> cases op a true true <;> rfl

/-! ## A whole circuit -/

section
variable {In Out : Type} {s : ℕ} (C : Gates In Out s)

/-- The values on the wires of `C` (inputs, constants and gates) after its first `m` gates. The other gates still hold zero. -/
def wireValues (m : ℕ) (x : In → Bool) (v : In ⊕ F2 ⊕ Fin s) : Bool :=
  F2.toBool (v.elim (F2.ofBool ∘ x) (Sum.elim id fun g => if g.val < m then C.value (F2.ofBool ∘ x) g else 0))

theorem wireValues_out (x : In → Bool) (k : Out) : wireValues C s x (C.out k) = F2.toBool (C.run (F2.ofBool ∘ x) k) := by
  simp only [wireValues, Gates.run, Fin.is_lt, ite_true]

variable [DecidableEq In]

/-- A gate that reads its own wire reads the constant zero. -/
def sourceWire (g : Fin s) (v : In ⊕ F2 ⊕ Fin s) : In ⊕ F2 ⊕ Fin s := if v = .inr (.inr g) then .inr (.inl 0) else v

theorem sourceWire_ne (g : Fin s) (v : In ⊕ F2 ⊕ Fin s) : sourceWire g v ≠ .inr (.inr g) := by
  unfold sourceWire
  split_ifs with h
  exacts [by simp, h]

/-- Gate `g` adds its value to its wire. -/
def computeGate (g : Fin s) : (In ⊕ F2 ⊕ Fin s → Bool) → In ⊕ F2 ⊕ Fin s → Bool :=
  flipIf (.inr (.inr g)) fun z =>
    F2.toBool (C.op g (F2.ofBool (z (sourceWire g (C.left g)))) (F2.ofBool (z (sourceWire g (C.right g)))))

theorem computeGate_wireValues (g : Fin s) (x : In → Bool) : computeGate C g (wireValues C g x) = wireValues C (g + 1) x := by
  have reads (v) : F2.ofBool (wireValues C g x (sourceWire g v)) = Gates.read (F2.ofBool ∘ x) (C.value (F2.ofBool ∘ x)) g v := by
    rw [wireValues, F2.ofBool_toBool, sourceWire]
    split_ifs with own
    exacts [by simp [own, Gates.read], rfl]
  rw [computeGate, flipIf, reads, reads, ← Gates.value_eq]
  ext (i | c | h)
  · simp [wireValues]
  · simp [wireValues]
  · by_cases same : h = g
    · simp [wireValues, same, F2.toBool]
    · have earlier : h.val < g + 1 ↔ h.val < g := by have := Fin.val_ne_of_ne same; omega
      rw [update_of_ne (by simpa using same)]
      simp only [wireValues, Sum.elim_inr, earlier]

end

/-- A circuit of standard gates computes the values of all the wires. -/
theorem exists_compiles_wireValues {s : α → ℕ} {C : ∀ a, Gates (ι a) Unit (s a)} (hι : Listed e ι) (hs : PTime e s)
    (hC : PTime e C) : ∃ U : ∀ a, Op (ι a ⊕ F2 ⊕ Fin (s a) → Bool), Compiles e U Empty.elim ∧
      ∀ a x, U a *ᵥ ket (Sum.elim x fun _ => false) = ket (wireValues (C a) (s a) x) := by
  have wires : Listed e fun a => ι a ⊕ F2 ⊕ Fin (s a) := by ptime
  have gate : Compiles (ext e fun a => Fin (s a)) (fun p => basisMap (computeGate (C p.1) p.2)) Empty.elim :=
    Compiles.flip_op (α := Σ a, Fin (s a)) (ι := fun p => ι p.1 ⊕ F2 ⊕ Fin (s p.1))
      (op := fun p u v => F2.toBool ((C p.1).op p.2 (F2.ofBool u) (F2.ofBool v))) (t := fun p => .inr (.inr p.2))
      (i := fun p => sourceWire p.2 ((C p.1).left p.2)) (j := fun p => sourceWire p.2 ((C p.1).right p.2))
      (by ptime) (by ptime) (by unfold sourceWire; ptime) (by unfold sourceWire; ptime) (by ptime)
      (fun _ => sourceWire_ne _ _) fun _ => sourceWire_ne _ _
  obtain ⟨U, hU, computes⟩ := Compiles.exists_chain (ι := fun a => ι a ⊕ F2 ⊕ Fin (s a)) gate wires hs
    (fun a m x => ket (wireValues (C a) m x)) fun a g x => by rw [basisMap_mulVec_ket, computeGate_wireValues]
  have one := Compiles.flip_always (O := Empty.elim) (t := fun a => (.inr (.inl 1) : ι a ⊕ F2 ⊕ Fin (s a))) wires (by ptime)
  refine ⟨_, hU.mul one, fun a x => ?_⟩
  have constants : flipIf (.inr (.inl 1)) (fun _ => true) (Sum.elim x fun _ => false) = wireValues (C a) 0 x := by
    ext (i | c | g)
    · simp [flipIf, wireValues]
    · simp [flipIf, wireValues, update_apply, F2.toBool]
    · simp [flipIf, wireValues, F2.toBool]
  rw [← mulVec_mulVec, basisMap_mulVec_ket, constants, computes]

end QuantumOracleQueries
