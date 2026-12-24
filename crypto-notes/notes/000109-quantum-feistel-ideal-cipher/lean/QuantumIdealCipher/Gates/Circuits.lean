import QuantumIdealCipher.Gates.Compiling
import QuantumIdealCipher.Gates.Steps
import QuantumIdealCipher.Background.Renaming
import QuantumIdealCipher.Compiler

/-! # A polynomial-time program is an efficient operator

Every step of a compiled circuit is its own inverse, so the algorithm that computes its effect also undoes it. That
makes each step efficient, and the circuit is a loop over its steps and queries. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity Machine
open scoped Kronecker
set_option synthInstance.maxSize 4096

section
variable {σ : Shape} {C W X E : Type} {n L D m k : ℕ} [Fintype W] [DecidableEq W]

/-! ## The steps of a compiled circuit -/

/-- The kind of the step does not depend on `x`, and the step is its own inverse. -/
structure Regular (n : ℕ) (S : X → Step C W) : Prop where
  kind : ∀ x x', (S x).kind = (S x').kind
  twice : ∀ x (s : C × (W → Word n)), ((S x).effect ((S x).effect s).2).2 = s

theorem Regular.permute {f : X → C → C} {h : ∀ x, Function.Involutive (f x)} :
    Regular (W := W) n fun x => .permute (f x) (h x) :=
  ⟨fun _ _ => rfl, fun x s => Prod.ext (h x s.1) ((act_one _).trans (act_one _))⟩

theorem Regular.involution (M : X → C → W → Form W) (twice : ∀ x c i, combine (M x c) (M x c i) = .reg i) :
    Regular n fun x => .involution (M x) (twice x) := by
  refine ⟨fun _ _ => rfl, fun x (c, y) => Prod.ext rfl (funext fun i => ?_)⟩
  calc combine (fun j => combine y (M x c j)) (M x c i)
    _ = combine y (combine (M x c) (M x c i)) := (map_combine (M x c) (combine y) (M x c i)).symm
    _ = y i := by rw [twice, combine_reg]

theorem Regular.addition {A B : Type} [Fintype A] [Fintype B] {src : A → W} {dst : B → W} {M : X → C → B → Form A}
    (apart : ∀ a b, dst b ≠ src a := by simp) : Regular n fun x => .addition src dst apart (M x) :=
  .involution _ _

theorem Regular.exchange {i : W} {j : X → C → W} : Regular n fun x => .exchange i (j x) := .involution _ _

theorem Regular.record {I : Type} [Fintype I] {kind : TestKind} {test : X → Stack D m → C → I → Form W}
    {value : X → Stack D m → C → (I → Bool) → Word m} :
    Regular n fun x => (record k kind (test x) (value x) : Instruction σ C W L D m) :=
  ⟨fun _ _ => rfl, fun x s => by simp [Step.effect, Machine.record, Step.run_batch, write]⟩

/-- Every step of the circuit is regular. -/
def AllRegular (n : ℕ) (T : List (Option (X → Step C W))) : Prop := ∀ S, some S ∈ T → Regular n S

namespace AllRegular
variable {T T' : List (Option (X → Step C W))} {S : X → Step C W}

theorem nil : AllRegular n ([] : List (Option (X → Step C W))) := nofun

theorem cons (h : Regular n S) (h' : AllRegular n T) : AllRegular n (some S :: T) := by simpa [AllRegular, h] using h'

theorem query (h : AllRegular n T) : AllRegular n (none :: T) := by simpa [AllRegular] using h

theorem append (h : AllRegular n T) (h' : AllRegular n T') : AllRegular n (T ++ T') :=
  fun S mem => (List.mem_append.1 mem).elim (h S) (h' S)

theorem reverse (h : AllRegular n T) : AllRegular n T.reverse := fun S mem => h S (List.mem_reverse.1 mem)

end AllRegular

theorem Machine.Compiles.regular [DecidableEq C] {p : Program σ C W E} {env : X → Stack D m → Option E}
    {T : Machine.Circuit σ C W L D m X} (h : Compiles p k env T) : AllRegular n T := by
  induction h with
  | skip => exact .nil
  | seq _ _ ih ih' => exact ih.append ih'
  | inv _ ih => exact ih.reverse
  | call _ ih => exact ih
  | when _ _ _ ih => exact .cons .permute (ih.append (.cons .permute .nil))
  | observe _ _ _ ih => exact .cons .record (ih.append (.cons .record .nil))
  | control => exact .cons .permute <| .cons .permute <| .cons .permute .nil
  | assign => exact .cons .addition <| .cons .addition <| .cons .addition <| .cons .addition .nil
  | draw => exact .cons .exchange <| .cons .permute <| .cons .permute <| .cons .permute .nil
  | query =>
    exact .cons .permute <| .cons .addition <| .query <| .cons .addition <| .query <| .cons .addition <|
      .cons .permute .nil

/-- Separates the port from the other registers. -/
def splitPort : (σ.Request × C) × (σ.Port ⊕ W → Word n) ≃ (σ.Request × (σ.Port → Word n)) × C × (W → Word n) :=
  ((Equiv.refl _).prodCongr (.sumArrowEquivProdArrow ..)).trans (.prodProdProdComm ..)

namespace CircuitFamily
variable (T : CircuitFamily σ C W X)

/-- Step number `i`, with a step that does nothing in place of a query. -/
def stepAt (i : ℕ) : X → Step (σ.Request × C) (σ.Port ⊕ W) := (T[i]?.getD none).getD fun _ => .permute id fun _ => rfl

theorem regular_stepAt (regular : AllRegular n T) (i : ℕ) : Regular n (T.stepAt i) := by
  rw [stepAt]
  rcases h : T[i]? with _ | _ | S
  exacts [.permute, .permute, regular _ (List.mem_of_getElem? h)]

theorem effect_stepAt (i : ℕ) (x : X) (s : (σ.Request × C) × (σ.Port ⊕ W → Word n)) :
    (T.stepAt i x).effect s = ((T.effects x s)[i]?.getD none).getD (false, s) := by
  rw [stepAt, effects, List.getElem?_map]
  rcases T[i]? with _ | _ | S
  exacts [Prod.ext rfl (Prod.ext rfl (act_one _)), Prod.ext rfl (Prod.ext rfl (act_one _)), rfl]

/-! ## The operator of a circuit, for any operator in place of its queries -/

variable [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] {A : Op (σ.Request × (σ.Port → Word n))}

variable (A) in
/-- The operator of one step or query, with the data `X` in superposition, if a query applies `A` to the port. -/
def stepOp (S : Option (X → Step (σ.Request × C) (σ.Port ⊕ W))) : Op (X × (σ.Request × C) × (σ.Port ⊕ W → Word n)) :=
  controlled fun x => S.elim ((A ⊗ₖ (1 : Op _)).submatrix splitPort splitPort) fun S => (S x).op n

variable (A) in
/-- The operator of the whole circuit. -/
def unitary : Op (X × (σ.Request × C) × (σ.Port ⊕ W → Word n)) := T.foldr (fun S rest => rest * stepOp A S) 1

theorem exists_controlled (h : IsUnitary A) : ∃ U : X → Op _, (∀ x, IsUnitary (U x)) ∧ T.unitary A = controlled U := by
  induction T with
  | nil => exact ⟨fun _ => 1, fun _ => isUnitary_one, controlled_one.symm⟩
  | cons S T ih =>
    obtain ⟨U, unitary, eq⟩ := ih
    refine ⟨_, fun x => (unitary x).mul ?_, (congrArg (· * _) eq).trans (controlled_mul ..)⟩
    cases S with
    | some S => exact (S x).isUnitary_op
    | none => exact isUnitary_reindex (h.kronecker isUnitary_one) splitPort

/-- The data are only read. -/
theorem eq_of_unitary_ne_zero (h : IsUnitary A) {y x} (ne : T.unitary A y x ≠ 0) : y.1 = x.1 := by
  obtain ⟨U, -, same⟩ := T.exists_controlled h
  rw [same] at ne
  exact not_not.1 fun different => ne (ite_eq_right different)

/-- With the query to an oracle `O`, it is the operator that was analyzed. -/
theorem unitary_eq (O : Oracle σ (Word n)) :
    T.unitary (basisMap fun p => (p.1, Sum.elim (fun i => p.2 (.inl i))
      fun l => p.2 (.inr l) + O.answer ⟨p.1.1, p.1.2, fun i => p.2 (.inl i)⟩ l)) =
    controlled fun x => (T.given x).op O := by
  induction T with
  | nil => exact controlled_one.symm
  | cons S T ih =>
    refine ((congrArg (· * _) ih).trans (controlled_mul ..)).trans (congrArg _ (funext fun x => ?_))
    cases S with
    | some S => rfl
    | none =>
      refine congrArg (_ * ·) (Matrix.ext fun y z => ?_)
      rw [Option.elim_none, basisMap_beside]
      exact if_congr (splitPort.apply_eq_iff_eq (y := O.ask z)) rfl rfl

end CircuitFamily
end

/-! ## It is efficient -/

variable {α : Type} {e : α → Complexity.Tree} {σ : α → Shape} {C W X F : α → Type} {n L : α → ℕ} [∀ a, Coded (σ a).Tag]
  [∀ a, Coded (C a)] [∀ a, Fintype (C a)] [∀ a, DecidableEq (C a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, DecidableEq (W a)]
  [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {O : ∀ a, F a → QGate} {A : ∀ a, F a → Op ((σ a).Request × ((σ a).Port → Word (n a)))} {x₀ : ∀ a, X a} {c₀ : ∀ a, C a}
  (hσ : PShape e σ) (hX : Stored e X) (hC : Stored e C) (hW : Listed e W) (hn : PTime e n)
include hX hC hW hn

include hσ in
theorem EfficientOp.query_at_port (hA : EfficientOp e O True A fun _ => 1) :
    EfficientOp e O True (fun a f => CircuitFamily.stepOp (C := C a) (W := W a) (X := X a) (A a f) none)
      fun _ => 1 := by
  have beside := (hA.kronecker_one (Y := fun a => C a × (W a → Word (n a))) (by ptime)).rename
    (V := fun a f => (A a f ⊗ₖ (1 : Op _)).submatrix splitPort (splitPort (C := C a) (W := W a)))
    (fun _ s => ((s.1.1, fun i => s.2 (.inl i)), s.1.2, fun i => s.2 (.inr i)))
    (fun _ s => ((s.1.1, s.2.1), Sum.elim s.1.2 s.2.2)) (fun _ => splitPort.left_inv) (fun _ _ => rfl)
    fun _ _ _ _ => rfl
  exact (beside.one_kronecker hX).congr (fun _ _ => controlled_const _) fun _ => rfl

-- The kind of a step is found by running it on some values `x₀` and `c₀`.
variable (hx : PTime e x₀) (hc : PTime e c₀)
include hx hc

theorem EfficientOp.regular {S : ∀ a, X a → Step (C a) (W a)} (regular : ∀ a, Regular (n a) (S a))
    {effect : ∀ a, X a → C a × (W a → Word (n a)) → Bool × C a × (W a → Word (n a))}
    (heffect : PTime (ext (ext e X) fun y => C y.1 × (W y.1 → Word (n y.1))) fun y => effect y.1.1 y.1.2 y.2)
    (effect_eq : ∀ a x s, (S a x).effect s = effect a x s) :
    EfficientOp e O True (fun a _ => controlled fun x => (S a x).op (n a)) fun _ => 0 := by
  have run : PTime (ext e fun a => X a × C a × (W a → Word (n a)))
      fun y => (y.2.1, ((S y.1 y.2.1).effect y.2.2).2) := by
    simp only [effect_eq]
    ptime
  have kind : PDec e fun a => ((S a (x₀ a)).effect (c₀ a, fun _ (_ : Fin (n a)) => 0)).1 = true := by
    simp only [effect_eq]
    ptime
  refine .step hX hC hW hn kind (fun a x => ?_)
    (.of_inverse (fun a y => (y.1, ((S a y.1).effect y.2).2)) (fun a _ => Prod.ext rfl ((regular a).twice ..)) run run)
  rw [(regular a).kind x (x₀ a)]
  exact decide_eq_true_iff.symm

variable (hA : EfficientOp (ext e fun _ => ℕ) (fun p => O p.1) True (fun p => A p.1) fun _ => 1)
include hσ hA

/-- A circuit is efficient if its steps are regular and one algorithm computes their effects. -/
theorem EfficientOp.circuit {T : ∀ a, CircuitFamily (σ a) (C a) (W a) (X a)} (steps : PSteps e n T)
    (regular : ∀ a, AllRegular (n a) (T a)) :
    EfficientOp e O True (fun a f => (T a).unitary (A a f)) fun a => (T a).queries := by
  obtain ⟨effects, _, effects_eq⟩ :
      ∃ effects : ∀ a (_ : X a) (_ : ((σ a).Request × C a) × ((σ a).Port ⊕ W a → Word (n a))), List (Option (Bool × _)),
        (PTime (ext (ext e X) fun y => ((σ y.1).Request × C y.1) × ((σ y.1).Port ⊕ W y.1 → Word (n y.1)))
          fun y => effects y.1.1 y.1.2 y.2) ∧ ∀ a x s, (T a).effects x s = effects a x s :=
    ⟨fun a => (T a).effects, steps, fun _ _ _ => rfl⟩
  obtain ⟨isQuery, _, isQuery_eq⟩ : ∃ l : α → List Bool, PTime e l ∧ ∀ a, l a = (T a).map Option.isNone :=
    ⟨fun a => (effects a (x₀ a) (((false, default), c₀ a), fun _ _ => 0)).map fun S => S.isNone, by ptime,
      fun a => by simp [← effects_eq, CircuitFamily.effects]⟩
  -- Number `i` is efficient, with `i` among the parameters, whether it is a step or a query.
  have step := EfficientOp.regular (e := ext e fun _ => ℕ) (O := fun p => O p.1) (n := (n ·.1)) (x₀ := (x₀ ·.1))
    (c₀ := fun p => ((false, default), c₀ p.1)) (S := fun p => (T p.1).stepAt p.2) (hX.pull _ ptree_ext) (by ptime)
    (by ptime) (by ptime) (by ptime) (by ptime) (fun p => (T p.1).regular_stepAt (regular p.1) p.2)
    (effect := fun p x s => ((effects p.1 x s)[p.2]?.getD none).getD (false, s)) (by ptime)
    fun p x s => by rw [CircuitFamily.effect_stepAt, effects_eq]
  have query := EfficientOp.query_at_port (hσ.pull _ ptree_ext) (hX.pull _ ptree_ext) (hC.pull _ ptree_ext)
    (hW.pull _ ptree_ext) (hn.pull _ ptree_ext) hA
  have each : EfficientOp (ext e fun _ => ℕ) (fun p => O p.1) True
      (fun p f => CircuitFamily.stepOp (A p.1 f) ((T p.1)[p.2]?.getD none))
      fun p => if ((T p.1)[p.2]?.getD none).isNone then 1 else 0 := by
    refine (EfficientOp.ite (c := fun p : Σ _ : α, ℕ => (isQuery p.1)[p.2]?.getD true = true) (by ptime)
      query step).congr (fun p f => ?_) fun p => ?_
    all_goals
      simp only [CircuitFamily.stepAt, isQuery_eq, List.getElem?_map]
      rcases (T p.1)[p.2]? with _ | _ | S <;> rfl
  have all := EfficientOp.loop (O := O) (l := fun a => List.range (isQuery a).length)
    (U := fun a i f => CircuitFamily.stepOp (A a f) ((T a)[i]?.getD none))
    (q := fun a i => if ((T a)[i]?.getD none).isNone then 1 else 0) (by ptime) (by ptime) each
  have listed (a) : T a = (List.range (isQuery a).length).map fun i => (T a)[i]?.getD none :=
    List.ext_getElem (by simp [isQuery_eq]) fun i h _ => by simp [h]
  refine all.congr (fun a f => (congrArg (CircuitFamily.unitary · _) (listed a)).trans List.foldr_map)
    fun a => (congrArg CircuitFamily.queries (listed a)).trans ?_
  induction List.range _ with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih, add_comm]
    exact List.countP_cons

/-- **A polynomial-time program is implemented by an efficient operator**, with a stack of polynomial size `N`. -/
theorem PProgram.exists_efficient {p : ∀ a, Program (σ a) (C a) (W a) (X a)} (h : PProgram e p) (hL : PTime e L) :
    ∃ (N : α → ℕ) (T : ∀ a, Machine.Circuit (σ a) (C a) (W a) (L a) (N a) (N a) (X a)), PTime e N ∧
      (∀ a, (p a).Implemented 0 (T a)) ∧
      EfficientOp e O True (fun a f => (T a).unitary (A a f)) fun a => (T a).queries := by
  obtain ⟨N, hN, compiles⟩ := h.compilesWithin
  obtain ⟨N', hN', codec⟩ :=
    Stored.exists_codec (e := e) (J := fun a => Flagged (C a) (L a) × Flagged (C a) (L a)) (by ptime)
  have size := hN.addNat hN'
  obtain ⟨T, compiles, steps⟩ := compiles X n L (fun a => N a + N' a) (fun a => N a + N' a) (fun _ => 0)
    (fun _ x _ => some x) ⟨hσ, hW, hn, hL, size, codec _ size fun _ => Nat.le_add_left ..⟩ (.const 0) (by ptime)
    fun _ => ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  refine ⟨_, T, size, fun a => (compiles a).implemented, ?_⟩
  exact .circuit (c₀ := fun a => ((c₀ a, fun _ => false), fun _ _ => 0)) hσ hX (by ptime) (by ptime) hn hx (by ptime) hA
    steps fun a => (compiles a).regular

end QuantumIdealCipher
