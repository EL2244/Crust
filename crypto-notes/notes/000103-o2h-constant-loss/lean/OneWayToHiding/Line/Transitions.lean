import OneWayToHiding.Line.Recursion
import OneWayToHiding.Walk.Blocks

/-! # The circuit for one edge

All our transitions follow one recipe: test a query, act on the two qubits of the walk, move to the other end of the edge, act on
the shared qubits, and undo the test. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
variable {a b h m : ℕ} {G : Type}

/-- What is done at each stage. Below, `crucial` is the result of the test, and `right` says at which end of the edge we are. -/
structure Recipe (a b : ℕ) (G : Type) where
  tested : Junction a b G := none
  qubits : (crucial : Bool) → Op (Bool × Bool) := fun _ => 1
  moves : (crucial inactive : Bool) → Bool := fun _ _ => false
  shared : (crucial right inactive : Bool) → Action a b G := fun _ _ _ => idle

/-- A state, by the values of `crucial` and `right`. -/
abbrev EdgeState (G : Type) : Type := Bool → Bool → Site G

open Classical in
def afterTest (j : Junction a b G) (o : Oracles a b) (Φ : EdgeState G) : EdgeState G :=
  fun χ right w z => Φ (xor χ (decide (Junction.Crucial o.S j z))) right w z

theorem afterTest_quiet {j : Junction a b G} {o : Oracles a b} (quiet : ∀ z, ¬Junction.Crucial o.S j z) (Φ : EdgeState G) :
    afterTest j o Φ = Φ := by
  funext χ right w z; simp [afterTest, quiet z]

theorem afterTest_none (o : Oracles a b) (Φ : EdgeState G) : afterTest none o Φ = Φ :=
  afterTest_quiet (j := none) (fun _ => not_false) Φ

def Recipe.apply (R : Recipe a b G) (o : Oracles a b) (Φ : EdgeState G) : EdgeState G :=
  afterTest R.tested o fun χ right w =>
    R.shared χ right w.1 o (onQubits (R.qubits χ) (afterTest R.tested o Φ χ (xor right (R.moves χ w.1))) w)

/-- The transitions whose recipes use only `mirrors` on the two qubits and `𝓐` on the shared qubits. -/
def transitions (mirrors : List (Op (Bool × Bool))) (𝓐 : Set (Action a b G)) : Set (Transition a b G) :=
  {g | ∃ R : Recipe a b G, (∀ χ, R.qubits χ ∈ 1 :: mirrors) ∧ (∀ χ right inactive, R.shared χ right inactive ∈ insert idle 𝓐) ∧
    ∀ o Φ, (R.apply o Φ false false, R.apply o Φ false true) = g o (Φ false false, Φ false true)}

theorem onQubits_apply {ι : Type} (M : Op (Bool × Bool)) (φ : Bool × Bool → Ket ι) (w : Bool × Bool) (z : ι) :
    onQubits M φ w z = (M *ᵥ (φ · z)) w := by
  simp only [onQubits, Finset.sum_apply]; rfl

@[simp] theorem onQubits_one {ι : Type} (φ : Bool × Bool → Ket ι) : onQubits 1 φ = φ := by
  funext w z; rw [onQubits_apply, one_mulVec]

/-! ## The stages as circuits -/

/-- The two qubits of the walk, the result of the test, and the end of the edge. -/
abbrev Register : Type := (Bool ⊕ Unit) ⊕ Unit

abbrev pair : (Bool → Bool) ≃ Bool × Bool := Equiv.boolArrowEquivProd Bool

def bits (χ right : Bool) (w : Bool × Bool) : Register → Bool := Sum.elim (Sum.elim (pair.symm w) fun _ => χ) fun _ => right

def view (Ψ : Ket (G ⊕ Register → Bool)) : EdgeState G := fun χ right w => slice Ψ (bits χ right w)

/-- One cheap family performs the stage `M i` for every `i` that is `permitted`. -/
def Stage (h m : ℕ) {I : Type} (permitted : I → Prop) (M : I → Oracles a b → EdgeState G → EdgeState G) : Prop :=
  ∃ 𝓕 : Set (Action a b (G ⊕ Register)), Cheap h 𝓕 m 0 ∧ ∀ i, permitted i → ∃ U ∈ 𝓕, ∀ o Ψ, view (U o Ψ) = M i o (view Ψ)

theorem stage_test (width : a + 1 ≤ h) (hm : h ≤ 2 ^ m) : Stage h (m + 1) (fun _ : Junction a b G => True) afterTest := by
  refine ⟨_, optional_call (hasCircuit_test (b := b) _) (by simpa using width.trans hm) hm, ?_⟩
  rintro (_ | ⟨_ | _, w⟩) -
  case some.false =>
    let wires : Fin a ⊕ Unit ↪ G ⊕ Register := (Embedding.inl.trans w).sumMap (Embedding.inr.trans Embedding.inl)
    refine ⟨_, .inr ⟨wires, rfl⟩, fun o Ψ => ?_⟩
    funext χ right v z
    refine congrArg Ψ (funext fun q => ?_)
    rcases q with _ | (_ | _) | _
    case inr.inl.inr => exact answer_output wires _ _ ()
    all_goals exact answer_of_ne wires _ _ fun _ e => by cases e
  all_goals exact ⟨_, .inl rfl, fun o Ψ => (afterTest_quiet (by exact fun _ => not_false) (view Ψ)).symm⟩

theorem stage_qubits {mirrors : List (Op (Bool × Bool))} (unitary : ∀ M ∈ mirrors, IsUnitary M) :
    Stage h (2 + mirrors.length + 1) (fun M : Bool → Op (Bool × Bool) => ∀ χ, M χ ∈ mirrors)
      fun M (_ : Oracles a b) (Φ : EdgeState G) χ right => onQubits (M χ) (Φ χ right) := by
  let gate (M : Op (Bool × Bool)) : Action a b Bool := ofMatrix (M.submatrix pair pair)
  let U (M : Bool → Op (Bool × Bool)) : Action a b (G ⊕ Register) :=
    placed Embedding.inr (placed Embedding.inl (selected fun c : Unit → Bool => gate (M (c ()))))
  have gates := optional_unionList (h := h) (𝓕 := fun M => {gate M}) mirrors fun M hM =>
    optional_gate (by simp) <| isIsometry_of_normSq fun ψ => by
      rw [submatrix_mulVec_equiv, normSq_comp_equiv, IsIsometry.normSq_mulVec (unitary M hM), normSq_comp_equiv]
  refine ⟨U '' {M | ∀ χ, M χ ∈ mirrors}, (Cheap.select_one gates).place ?_, fun M hM => ⟨_, ⟨M, hM, rfl⟩, fun o Ψ => ?_⟩⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨_, _, ⟨_, fun c => .inr ⟨_, hM (c ()), rfl⟩, rfl⟩, (placed_placed ..).symm⟩
  · funext χ right w z
    simp only [U, placed_inl]
    simp only [view, slice, placed, selected, gate, ofMatrix, submatrix_mulVec_equiv, overwrite_inr, onQubits_apply]
    rfl

theorem stage_move : Stage h 10 (fun _ : Bool → Bool → Bool => True)
    fun moves (_ : Oracles a b) (Φ : EdgeState G) χ right w => Φ χ (xor right (moves χ w.1)) w := by
  refine ⟨Set.range fun σ : Equiv.Perm (Register → Bool) => placed Embedding.inr (permute σ),
    ((cheap_permute (G := Register) (k := 4) (by simp)).mono subset_rfl (by simp) le_rfl).place
      (by rintro _ ⟨σ, rfl⟩; exact ⟨_, _, ⟨σ, rfl⟩, rfl⟩), fun moves _ => ?_⟩
  have flip := flipIf_involutive (t := (.inr () : Register)) (f := fun c => moves (c (.inl (.inr ()))) (c (.inl (.inl false))))
    (by simp)
  refine ⟨_, ⟨flip.toPerm, rfl⟩, fun o Ψ => ?_⟩
  funext χ right w z
  exact congrArg Ψ ((overwrite_inr ..).trans (by ext (_ | _ | _) <;> rfl))

variable [Finite G] {𝓐 : Set (Action a b G)}

theorem stage_shared (H : Optional h 𝓐 m) :
    Stage h (m + 4) (fun U : Bool → Bool → Bool → Action a b G => ∀ χ right inactive, U χ right inactive ∈ insert idle 𝓐)
      fun U o Φ χ right w => U χ right w.1 o (Φ χ right w) :=
  ⟨_, (Cheap.select H Register).mono subset_rfl (by simp) le_rfl, fun U hU =>
    ⟨_, ⟨fun c => U (c (.inl (.inr ()))) (c (.inr ())) (c (.inl (.inl false))), fun _ => hU .., rfl⟩, fun _ _ => rfl⟩⟩

/-- The bottom of the recursion. -/
theorem one_edge {mirrors : List (Op (Bool × Bool))} (unitary : ∀ M ∈ mirrors, IsUnitary M) (H : Optional h 𝓐 m)
    (width : a + 1 ≤ h) (hm : h ≤ 2 ^ m) (big : mirrors.length + 6 ≤ m) :
    Handles h 4 (walks (transitions mirrors 𝓐) 2 1) (m + 10) 0 := by
  obtain ⟨_, tests, test⟩ := stage_test (b := b) (G := G) width hm
  obtain ⟨_, turns, turn⟩ := stage_qubits (a := a) (b := b) (h := h) (G := G) (List.forall_mem_cons.2 ⟨isUnitary_one, unitary⟩)
  obtain ⟨_, moves, move⟩ := stage_move (a := a) (b := b) (h := h) (G := G)
  obtain ⟨_, acts, act⟩ := stage_shared H
  have up {𝓕 : Set (Action a b (G ⊕ Register))} {m} (H : Cheap h 𝓕 m 0) (m') (le : m ≤ m') := H.mono subset_rfl le le_rfl
  have all := ((((up tests (m + 4) (by omega)).andThen (up turns _ (by rw [List.length_cons]; omega))).andThen
    (up moves _ (by omega))).andThen (up acts _ (by omega))).andThen (up tests _ (by omega))
  refine handles_of_code (k := 4) all (by simp) (by decide) (by omega) ?_
  rintro A _ ⟨short, W, odd, allowed, rfl⟩
  obtain ⟨e, two⟩ : ∃ e, ∀ x ∈ A, x = e ∨ x = e + 1 := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    obtain ⟨e, he, least⟩ :=
      Int.exists_least_of_bdd (P := (· ∈ A)) ⟨x - 2, fun y hy => by have := short x hx y hy; omega⟩ ⟨x, hx⟩
    exact ⟨e, fun y hy => by have := short y hy e he; have := least y hy; omega⟩
  obtain ⟨R, qubits, shared, gives⟩ : (fun o => within A (W o) e) ∈ transitions mirrors 𝓐 := by
    rcases (allowed.only (fun e => e ∈ A ∧ e + 1 ∈ A) e).1 with cut | mem
    · refine ⟨{}, fun _ => .head _, fun _ _ _ => .inl rfl, fun o Φ => Eq.trans ?_ (congrFun (congrFun cut o) _).symm⟩
      refine Prod.ext ?_ ?_ <;> funext w z <;> simp [Recipe.apply, afterTest, idle]
    · exact mem
  obtain ⟨U₁, mem₁, eq₁⟩ := test R.tested trivial
  obtain ⟨U₂, mem₂, eq₂⟩ := turn R.qubits qubits
  obtain ⟨U₃, mem₃, eq₃⟩ := move R.moves trivial
  obtain ⟨U₄, mem₄, eq₄⟩ := act R.shared shared
  refine ⟨fun x => bits false (decide (e < x)), fun x hx y hy v w same => ⟨?_, ?_⟩, U₁ ⨾ U₂ ⨾ U₃ ⨾ U₄ ⨾ U₁,
    ⟨_, ⟨_, ⟨_, ⟨_, mem₁, _, mem₂, rfl⟩, _, mem₃, rfl⟩, _, mem₄, rfl⟩, _, mem₁, rfl⟩, fun o Ψ Φ holds x hx => ?_⟩
  · have : e < x ↔ e < y := decide_eq_decide.1 (congrFun same (.inr ()))
    have := two x hx; have := two y hy; omega
  · exact pair.symm.injective (funext fun i => congrFun same (.inl (.inl i)))
  have recipe : view ((U₁ ⨾ U₂ ⨾ U₃ ⨾ U₄ ⨾ U₁) o Ψ) = R.apply o (view Ψ) := by simp only [andThen, eq₁, eq₂, eq₃, eq₄]; rfl
  have held (x) (hx : x ∈ A) : view Ψ false (decide (e < x)) = Φ x := funext (holds x hx)
  have left (he : e ∈ A) : view Ψ false false = Φ e := by simpa using held e he
  have right (he : e + 1 ∈ A) : view Ψ false true = Φ (e + 1) := by simpa using held _ he
  obtain ⟨new₀, new₁⟩ := Prod.ext_iff.1 (gives o (view Ψ))
  obtain ⟨run₀, run₁⟩ := Prod.ext_iff.1 (run_one_edge two (W o) odd Φ)
  dsimp only at new₀ new₁ run₀ run₁
  suffices goal : view ((U₁ ⨾ U₂ ⨾ U₃ ⨾ U₄ ⨾ U₁) o Ψ) false (decide (e < x)) = run (within A (W o)) odd 1 Φ x from congrFun goal
  rw [recipe]
  rcases two x hx with rfl | rfl
  · rw [decide_eq_false (lt_irrefl x), new₀, run₀]
    by_cases other : x + 1 ∈ A <;> simp [only, hx, other, left, right]
  · rw [decide_eq_true (lt_add_one e), new₁, run₁]
    by_cases other : e ∈ A <;> simp [only, hx, other, left, right]

end OneWayToHiding.Line
