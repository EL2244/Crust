import Mathlib
import Forrelation.Oracle.Machines
import Shared.Complexity.Machines.Universal

/-!
# The hierarchy is a countable family of shallow machines

This is all that the diagonalization needs to know about it. A machine of the hierarchy is a list of quantifiers, each with a
polynomial that gives the length of its string, in front of a polynomial-time oracle machine.
-/

noncomputable section
namespace Forrelation
open Complexity Finset Shared

/-- One countable family of shallow machines decides all the languages of the class `C O`, for every oracle `O`. -/
def ShallowClass (p : ℕ) (C : Lang → Set Lang) : Prop :=
  ∃ (I : Type) (_ : Countable I) (M : I → Machine), (∀ i, Shallow p (M i)) ∧ ∀ O, ∀ L ∈ C O, ∃ i, M i O = L

variable {p : ℕ}

/-! ## There are countably many machines -/

instance countable_polynomial : Countable (Polynomial ℕ) :=
  (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable

instance countable_turingMachine : Countable TuringMachine :=
  Function.Surjective.countable (f := TuringMachine.ofString) fun M => M.exists_description.elim fun _ h => ⟨_, h []⟩

instance countable_polyTime {α β : Type} [Coded α] [Coded β] : Countable {f : α → β // PolyTime f} := by
  choose M c computes using fun f : {f : α → β // PolyTime f} => f.2
  exact Function.Injective.countable (f := M) fun f g same =>
    Subtype.ext <| funext fun a => encode_injective ((computes f a).unique (same ▸ computes g a))

instance countable_decider : Countable {A : Decider // A.IsPolyTime} := by
  refine Function.Injective.countable (f := fun A : {A : Decider // A.IsPolyTime} =>
    ((⟨_, A.2.rounds⟩ : {f : List Bool → ℕ // PolyTime f}), (⟨_, A.2.query⟩ : {f : _ × _ → List Bool // PolyTime f}),
      (⟨_, A.2.output⟩ : {f : _ × _ → Bool // PolyTime f}))) ?_
  rintro ⟨⟨rounds, query, output⟩, _⟩ ⟨⟨rounds', query', output'⟩, _⟩ same
  simpa [funext_iff] using same

/-! ## The classes -/

theorem shallowClass_P : ShallowClass p fun O => PWith {O} := by
  refine ⟨{A : Decider // A.IsPolyTime}, inferInstance, fun A => A.1.machine, fun A => Decider.shallow A.2, ?_⟩
  rintro _ L ⟨O, rfl, A, fast, correct, -⟩
  exact ⟨⟨A, fast⟩, by simp [Decider.machine, correct]⟩

/-- The class `C`, with an oracle from the class `D`. -/
theorem ShallowClass.comp {C D : Lang → Set Lang} (outer : ShallowClass p C) (inner : ShallowClass p D) :
    ShallowClass p fun O => {L | ∃ B ∈ D O, L ∈ C B} := by
  obtain ⟨I, _, M, shallow, covers⟩ := outer
  obtain ⟨I', _, M', shallow', covers'⟩ := inner
  refine ⟨I × I', inferInstance, fun i O => M i.1 (M' i.2 O), fun i => (shallow _).comp (shallow' _), ?_⟩
  rintro O L ⟨B, hB, hL⟩
  obtain ⟨i', rfl⟩ := covers' O B hB
  obtain ⟨i, rfl⟩ := covers _ L hL
  exact ⟨(i, i'), rfl⟩

theorem ShallowClass.union {C D : Lang → Set Lang} (left : ShallowClass p C) (right : ShallowClass p D) :
    ShallowClass p fun O => C O ∪ D O := by
  obtain ⟨I, _, M, shallow, covers⟩ := left
  obtain ⟨I', _, M', shallow', covers'⟩ := right
  refine ⟨I ⊕ I', inferInstance, Sum.elim M M', Sum.forall.2 ⟨shallow, shallow'⟩, ?_⟩
  rintro O L (member | member)
  · exact (covers O L member).elim fun i h => ⟨.inl i, h⟩
  · exact (covers' O L member).elim fun i h => ⟨.inr i, h⟩

/-- Any number of machines for `C`, each with the language of the one below as its oracle. -/
theorem ShallowClass.stack {C : Lang → Set Lang} (shallow : ShallowClass p C) :
    ShallowClass p fun O => {L | Relation.TransGen (fun A B => B ∈ C A) O L} := by
  obtain ⟨I, _, M, shallow, covers⟩ := shallow
  refine ⟨List I × I, inferInstance, fun i O => i.1.foldr M (M i.2 O), fun ⟨upper, i⟩ => ?_,
    fun O L (member : Relation.TransGen _ O L) => ?_⟩
  · induction upper with
    | nil => exact shallow i
    | cons j _ ih => exact (shallow j).comp ih
  · induction member with
    | single h => exact (covers O _ h).elim fun i h => ⟨([], i), h⟩
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := ih
      obtain ⟨j, rfl⟩ := covers _ _ h
      exact ⟨(j :: i.1, i.2), rfl⟩

theorem polyBounded_eval (m : Polynomial ℕ) : PolyBounded fun n => m.eval n := by
  induction m using Polynomial.induction_on' with
  | add m m' h h' => simpa only [Polynomial.eval_add] using h.add h'
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

/-- The three quantifiers ∃, ∀ and Modₚ, in this order, over the strings of length `m(|x|)`. -/
def quantifier (p : ℕ) (m : Polynomial ℕ) : Fin 3 → Machine
  | 0, B => {x | ∃ y : List Bool, y.length = m.eval x.length ∧ encode (x, y) ∈ B}
  | 1, B => {x | ∀ y : List Bool, y.length = m.eval x.length → encode (x, y) ∈ B}
  | 2, B => {x | ¬ p ∣ witnesses B m x}

/-- They are an OR gate, an AND gate and a MODₚ gate. -/
theorem shallow_quantifier (m : Polynomial ℕ) : ∀ Q, Shallow p (quantifier p m Q)
  | 0 => shallow_of_quantifier (polyBounded_eval m) (.const 0)
    (fun _ => (inSizeDepth_exists fun _ => true).mono_gates fun _ => GateSet.andOr.andOrMod)
    fun B x => exists_string_iff.trans (by simp)
  | 1 => shallow_of_quantifier (polyBounded_eval m) (.const 0)
    (fun _ => (inSizeDepth_forall (fun _ => true) false).mono_gates fun _ => GateSet.andOr.andOrMod)
    fun B x => by simpa [quantifier] using (exists_string_iff (n := m.eval x.length) (E := fun y => encode (x, y) ∉ B)).not
  | 2 => shallow_of_quantifier (polyBounded_eval m) (.const 0) (fun _ => inSizeDepth_dvd p (fun _ => true) true)
    fun B x => by classical simp [quantifier, witnesses, Fintype.card_subtype]

theorem shallowClass_ModPH : ShallowClass p fun O => {L | ModPH p O L} := by
  obtain ⟨I, _, M, shallow, covers⟩ := shallowClass_P (p := p)
  refine ⟨List (Polynomial ℕ × Fin 3) × I, inferInstance, fun i O => i.1.foldr (fun Q => quantifier p Q.1 Q.2) (M i.2 O),
    fun ⟨quantifiers, i⟩ => ?_, fun O L (member : ModPH p O L) => ?_⟩
  · induction quantifiers with
    | nil => exact shallow i
    | cons Q _ ih => exact (shallow_quantifier Q.1 Q.2).comp ih
  · induction member with
    | polyTime fast => exact (covers O _ fast).elim fun i h => ⟨([], i), h⟩
    | some m _ ih => obtain ⟨i, rfl⟩ := ih; exact ⟨((m, 0) :: i.1, i.2), rfl⟩
    | all m _ ih => obtain ⟨i, rfl⟩ := ih; exact ⟨((m, 1) :: i.1, i.2), rfl⟩
    | mod m _ ih => obtain ⟨i, rfl⟩ := ih; exact ⟨((m, 2) :: i.1, i.2), rfl⟩

end Forrelation
