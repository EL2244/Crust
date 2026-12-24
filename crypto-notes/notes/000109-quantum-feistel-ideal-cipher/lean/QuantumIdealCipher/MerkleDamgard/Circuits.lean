import QuantumIdealCipher.MerkleDamgard.Calls
import QuantumIdealCipher.Equivalence.Evaluating

/-! # The simulator of the iteration, as uniform circuits

Each call is, exactly, a circuit of Hadamard and Toffoli gates and four hash queries, which a machine writes in
polynomial time. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker
set_option synthInstance.maxSize 4096
variable {α : Type} {e : α → Complexity.Tree}

/-- An operator may use the oracle's answer at a point, if it changes neither the answer nor the point. One query
fetches the answer, and another erases it. -/
theorem EfficientOp.withAnswer {Z Z' : α → Type} [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)]
    [∀ a, Coded (Z' a)] [∀ a, Fintype (Z' a)] [∀ a, DecidableEq (Z' a)] {ℓ o q : α → ℕ}
    {U : ∀ a, (Word (ℓ a) → Word (o a)) → Matrix (Z' a × Word (o a)) (Z a × Word (o a)) ℂ}
    (h : EfficientOp e (fun _ H => queryGate H) True U q) (hℓ : PTime e ℓ) (ho : PTime e o) (hZ : Stored e Z)
    (hZ' : Stored e Z') (point : ∀ a, Z a → Word (ℓ a)) (point' : ∀ a, Z' a → Word (ℓ a))
    (keeps : ∀ a H w z, U a H w z ≠ 0 → w.2 = z.2 ∧ point' a w.1 = point a z.1)
    (hpoint : PTime (ext e Z) fun p => point p.1 p.2 := by polytime)
    (hpoint' : PTime (ext e Z') fun p => point' p.1 p.2 := by polytime) :
    EfficientOp e (fun _ H => queryGate H) True
      (fun a H => (U a H).submatrix (fun z => (z, H (point' a z))) fun z => (z, H (point a z)))
      fun a => 1 + q a + 1 := by
  have entries (a H w z) : (basisMap (fun p : Z' a × Word (o a) => (p.1, p.2 + H (point' a p.1))) *
      (U a H * basisMap fun p : Z a × Word (o a) => (p.1, p.2 + H (point a p.1)))) w (z, 0) =
      U a H (w.1, w.2 + H (point' a w.1)) (z, H (point a z)) := by
    rw [mul_basisMap]
    refine (congrFun (basisMap_mulVec_of_involutive (fun _ => by simp [add_add_cancel_right])
      fun w => U a H w (z, 0 + H (point a z))) w).trans ?_
    rw [Function.comp_apply, zero_add]
  have all := ((ask (.word hℓ) (.word ho) hZ point hpoint).comp h).comp (ask (.word hℓ) (.word ho) hZ' point' hpoint')
  refine all.restrict (i := fun _ z => (z, 0)) (j := fun _ z => (z, 0)) (.of_inverse (fun _ p => p.1) fun _ _ => rfl)
    (.of_inverse (fun _ p => p.1) fun _ _ => rfl) hZ hZ' (fun a H z' z => ?_) fun a H w z nonzero => ?_
  · rw [entries, zero_add, submatrix_apply]
  · obtain ⟨answer, same⟩ := keeps a H _ _ (entries a H w z ▸ nonzero)
    dsimp only at answer same
    exact ⟨w.1, Prod.ext rfl (by simpa [same, eq_comm] using answer)⟩

@[ptime] theorem ptime_join {Z : α → Type} [∀ a, Coded (Z a)] {x : ∀ a, Option (Option (Z a))} (hx : PTime e x) :
    PTime e fun a => (x a).join := by
  have bind (a) : (x a).join = (x a).bind fun y => y := rfl
  simp only [bind]
  ptime

namespace MerkleDamgard
attribute [local irreducible] found

section
variable {ℓ o c size room : α → ℕ} (hℓ : PTime e ℓ) (ho : PTime e o) (hc : PTime e c) {z : ∀ a, Word (o a + c a + 1)}
  {hash next : ∀ a, Word (o a)} {x : ∀ a, Raw (ℓ a) (o a) (c a)}
include hℓ ho hc

/-! ## The change of format takes polynomial time -/

@[ptime] theorem ptime_found {g : ∀ a, Finset (Word (ℓ a) × Word (c a))} (hz : PTime e z) (hg : PTime e g) :
    PTime e fun a => found (z a) (g a) := by
  unfold found
  polytime

@[ptime] theorem ptime_target {node : ∀ a, Option (Option (Word (ℓ a)))} (hz : PTime e z) (hhash : PTime e hash)
    (hnode : PTime e node) : PTime e fun a => target (z a) (hash a) (node a) := by
  unfold target
  polytime

@[ptime] theorem ptime_front (hhash : PTime e hash) (hnext : PTime e next) (hx : PTime e x) :
    PTime e fun a => front (hash a) (next a) (x a) := by
  simp only [front]
  polytime

@[ptime] theorem ptime_back (hhash : PTime e hash) (hx : PTime e x) : PTime e fun a => back (hash a) (x a) := by
  simp only [back]
  polytime

@[ptime] theorem ptime_rejoin {u : ∀ a, Front (o a) (c a)} {v : ∀ a, Back (ℓ a) (o a) (c a)} (hhash : PTime e hash)
    (hnext : PTime e next) (hu : PTime e u) (hv : PTime e v) :
    PTime e fun a => rejoin (hash a) (next a) (u a) (v a) := by
  simp only [rejoin]
  polytime

theorem embeds_split (hsize : PTime e size) (hroom : PTime e room) (le : ∀ a, size a ≤ room a) (adds : Bool) :
    PEmbedding e fun a => split (ℓ := ℓ a) (o := o a) (c := c a) (size := size a) (room a) adds :=
  .of_inverse (fun a => unsplit (size a) adds) (fun a => unsplit_split (le a) adds)
    (by simp only [split, raw]; ptime) (by simp only [unsplit, joined]; ptime)

theorem stored_tables (hsize : PTime e size) : Stored e fun a => Tables (ℓ a) (o a) (c a) (size a) :=
  (stored_sparse hℓ hc hsize).prod (stored_sparse (by ptime) (by ptime) hsize)

theorem stored_state (hsize : PTime e size) : Stored e fun a => State (ℓ a) (o a) (c a) (size a) :=
  .prod (by ptime) (stored_tables hℓ ho hc hsize)

/-! ## So a call is efficient -/

variable {F : α → Type} {O : ∀ a, F a → QGate}

theorem efficient_onFront (hroom : PTime e room) (even : ∀ a, o a % 2 = 0 ∧ c a % 2 = 0) :
    EfficientOp e O True (fun a _ => onFront (ℓ a) (o a) (c a) (room a)) fun _ => 0 := by
  have behind : Stored e fun a => Behind (ℓ a) (o a) (c a) (room a) :=
    .prod (.prod (by ptime) (.prod (by ptime) (stored_tables hℓ ho hc hroom))) (by ptime)
  have inner := efficient_cellQuery (O := O) hc fun a => (even a).2
  have whole := efficient_cellQuery (e := e) (O := O) (w := fun a => o a + c a) (by ptime) fun a => by grind
  refine (((inner.kronecker_one whole.input).comp (whole.one_kronecker inner.input)).kronecker_one behind).congr
    (fun _ _ => ?_) fun _ => rfl
  simp only [onFront, frontQuery, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem efficient_call (hsize : PTime e size) (even : ∀ a, o a % 2 = 0 ∧ c a % 2 = 0) :
    EfficientOp e (fun a (H : Word (ℓ a) → Word (o a)) => queryGate H) True (fun a H => call (c a) (size a) H)
      fun _ => 4 := by
  have hroom : PTime e fun a => size a + 1 := by ptime
  have before := stored_state hℓ ho hc hsize
  have after := stored_state hℓ ho hc hroom
  have hash := (PLayout.word ho).stored
  have query := efficient_onFront (O := fun a (H : Word (ℓ a) → Word (o a)) => queryGate H) hℓ ho hc hroom even
  have formatted := query.restrict (embeds_split hℓ ho hc hsize hroom (fun _ => Nat.le_succ _) true)
    (embeds_split hℓ ho hc hroom hroom (fun _ => le_rfl) false)
    (V := fun a _ => (onFront (ℓ a) (o a) (c a) (size a + 1)).submatrix (split _ false) (split _ true))
    ((before.prod hash).prod hash) ((after.prod hash).prod hash) (fun _ _ _ _ => rfl)
    fun _ _ _ _ nonzero => (exists_split nonzero).elim fun _ same => ⟨_, same⟩
  have withChild := formatted.withAnswer hℓ ho (before.prod hash) (after.prod hash) (fun _ x => childOf x.1)
    (fun _ x => childOf x.1) fun _ _ _ _ nonzero => ⟨(congrArg (·.2.2) (behind_eq nonzero) :), (messages_eq nonzero).2⟩
  have withParent := withChild.withAnswer hℓ ho before after (fun _ x => parentOf x) (fun _ x => parentOf x)
    fun _ _ _ _ nonzero => ⟨(congrArg (·.2.1) (behind_eq nonzero) :), (messages_eq nonzero).1⟩
  exact withParent

end

/-- **Circuits written in polynomial time, with queries to the hash function alone, behave exactly like the sponge
paper's simulator (note 000094).** -/
theorem exists_circuits {ℓ o c : ℕ → ℕ} (hℓ : PolyTime ℓ) (ho : PolyTime o) (hc : PolyTime c)
    (even : ∀ n, o n % 2 = 0 ∧ c n % 2 = 0) :
    ∃ S : ℕ → UniversalSimulator, UniversalSimulator.Generated S ∧ ∀ n (f : (setting (ℓ n) (o n) (c n)).paths → _) q,
      Growth.Same ((S n).withOracle q (hashOf f)) (simulator f) q := by
  have ℓ' : PTime enc fun p : ℕ × ℕ => ℓ p.1 := by polytime
  have o' : PTime enc fun p : ℕ × ℕ => o p.1 := by polytime
  have c' : PTime enc fun p : ℕ × ℕ => c p.1 := by polytime
  have layout : CallLayout enc (fun n => Word (o n + c n + 1) × Word (o n + c n)) (fun n => Word (ℓ n))
      (fun n => Word (o n)) fun _ => 0 :=
    .of_surjective (IsString.prod .word .word).playout (fun _ => (FullLayout.prod (.word _) (.word _)).2)
      fun _ => (FullLayout.prod (.word _) (.word _)).1
  have efficient := efficient_call ℓ' o' c' (size := fun p => p.2) (by ptime) fun p => even p.1
  -- The calls leave no junk.
  have noJunk := efficient.restrict (i := fun _ x => x)
    (j := fun p (y : _ × Tables (ℓ p.1) (o p.1) (c p.1) (p.2 + 1) × Unit) => (y.1, y.2.1))
    (V := fun p H => of fun y x => call (c p.1) p.2 H (y.1, y.2.1) x) (.of_inverse (fun _ x => x) fun _ _ => rfl)
    (.of_inverse (fun _ y => (y.1, y.2, ())) fun _ _ => rfl) efficient.input
    (.prod (by ptime) (.prod (stored_tables ℓ' o' c' (by ptime)) (.const _))) (fun _ _ _ _ => rfl)
    fun _ _ y _ _ => ⟨(y.1, y.2, ()), rfl⟩
  obtain ⟨S, efficient, same⟩ := exists_universalSimulator_keeps (M := fun n => Tables (ℓ n) (o n) (c n))
    (G := fun _ _ => Unit) (blank := fun _ => (clip 0 ∅, clip 0 ∅)) (K := fun n H j _ => call (c n) j H) layout
    (stored_tables ℓ' o' c' (size := fun p => p.2) (by ptime)) (.const _) (by ptime) noJunk
    fun _ _ _ _ => KeepsStart.zero
  exact ⟨S, efficient.generated, fun n f q => same n q (hashOf f) _ _ (simulator_keeps f q)⟩

end MerkleDamgard
end QuantumIdealCipher
