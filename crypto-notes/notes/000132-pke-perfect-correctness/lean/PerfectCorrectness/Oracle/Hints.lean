import PerfectCorrectness.Relativized
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.ExtraGates.Rules
import Shared.Cryptography.Ideal.Simulation

/-!
# With the right hint, only queries are costly

The paper adds a PSPACE-complete language to the oracle, so that computation is free. Any function may safely be added if it
is chosen before the random tables. We add one that is made to measure: at one length, the oracle tells an attacker what to
ask next.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Function

/-- A tuple of bits as a question to the oracle. -/
def word {k : ℕ} (v : Str k) : List Bool := List.ofFn fun i => F2.toBool (v i)

@[simp] theorem length_word {k : ℕ} (v : Str k) : (word v).length = k := List.length_ofFn

/-- The first `k` bits of a string, which is continued with zeros. -/
def firstBits (k : ℕ) (w : List Bool) : Str k := fun i => F2.ofBool (w.getD i false)

@[simp] theorem firstBits_word_append {k : ℕ} (v : Str k) (w : List Bool) : firstBits k (word v ++ w) = v :=
  funext fun i => by simp [firstBits, word, List.getElem?_append_left]

@[simp] theorem firstBits_word {k : ℕ} (v : Str k) : firstBits k (word v) = v := by simpa using firstBits_word_append v []

theorem word_firstBits {k : ℕ} {w : List Bool} (h : w.length ≤ k) : (word (firstBits k w)).take w.length = w :=
  List.ext_getElem (by simpa using h) fun i _ hi => by simp [word, firstBits, hi]

/-- The oracle `O`, silenced on strings of more than `T` bits. -/
def cut (T : ℕ) (O : Oracle) : Oracle := fun w => if w.length ≤ T then O w else false

variable {X : Type} [Bits X] {O : Oracle} {k H : ℕ}

theorem hasCircWith_ask {v : X → Str k} (h : IsProj v) : HasCircWith O.gates (fun x => F2.ofBool (O (word (v x)))) k := by
  have gate := AddGatesWith.extra (G := O.gates) (A := inputs X) 0 k (fun v => F2.ofBool (O (word v)))
    (fun i x => v x i) 0 .start ⟨rfl, fun _ => rfl⟩ fun i => h ⟨i, ()⟩
  exact hasCircWith_F2.2 ⟨_, by omega, _, gate, .inl (by simp)⟩

/-- `O` gives the answers `hint` on the strings of `H` bits. -/
def HasHint (O : Oracle) (H : ℕ) (hint : Oracle) : Prop := ∀ w, w.length = H → O w = hint w

/-- A hint makes any one function easy. -/
theorem exists_hint [Faithful X] {ι : Type} [Fintype ι] (f : X → ι → F2) (room : len X + Fintype.card ι ≤ H) :
    ∃ hint, ∀ O, HasHint O H hint → HasCircWith O.gates f (H * H) := by
  classical
  have := Fintype.ofFinite (Idx X)
  obtain ⟨place⟩ : Nonempty (Idx X ⊕ ι ↪ Fin H) := Embedding.nonempty_of_card_le (by simpa [len] using room)
  let code (p : X × ι) : Str H := extend place (Sum.elim (bits p.1) (Pi.single p.2 1)) 0
  have read (p j) : code p (place j) = Sum.elim (bits p.1) (Pi.single p.2 1) j := place.injective.extend_apply ..
  have inj : Injective fun p => word (code p) := fun p p' h => by
    have same (j) : code p (place j) = code p' (place j) := by simpa using congrFun (congrArg (firstBits H) h) (place j)
    simp only [read] at same
    refine Prod.ext (Faithful.inj (funext fun i => same (.inl i))) (by_contra fun ne => ?_)
    simpa [ne] using same (.inr p.2)
  have proj (i : ι) : IsProj fun x => code (x, i) := by
    rintro ⟨t, _⟩
    by_cases used : ∃ j, place j = t
    · obtain ⟨j | j, rfl⟩ := used
      exacts [.inl ⟨j, funext fun x => (read (x, i) (.inl j)).symm⟩,
        .inr ⟨(Pi.single i 1 : ι → F2) j, funext fun x => (read (x, i) (.inr j)).symm⟩]
    · exact .inr ⟨0, funext fun x => (extend_apply' _ (0 : Str H) t used).symm⟩
  refine ⟨extend (fun p => word (code p)) (fun p => F2.toBool (f p.1 p.2)) default, fun O has => ?_⟩
  refine (HasCircWith.pi_const fun i => (hasCircWith_ask (proj i)).congr fun x => ?_).mono
    (Nat.mul_le_mul_right _ (by omega))
  rw [has _ (length_word _), inj.extend_apply _ _ (x, i), F2.ofBool_toBool]

/-! ## Walking down a decision tree -/

section Trees
variable {α : Type}

/-- The question at the root of a decision tree. -/
def nextQuestion : QueryAlg (List Bool) Bool α → List Bool
  | .ret _ => []
  | .ask w _ => w

/-- The tree that is left when that question has been answered. -/
def descend (O : Oracle) : QueryAlg (List Bool) Bool α → QueryAlg (List Bool) Bool α
  | .ret a => .ret a
  | .ask w k => k (O w)

theorem descend_congr {O O' : Oracle} {A : QueryAlg (List Bool) Bool α} (h : O (nextQuestion A) = O' (nextQuestion A)) :
    descend O A = descend O' A := by
  cases A
  exacts [rfl, congrArg _ h]

theorem iterate_descend {A : QueryAlg (List Bool) Bool α} {q : ℕ} (h : A.AtMost q) : (descend O)^[q] A = .ret (A.run O) := by
  induction q generalizing A with
  | zero => cases A; exacts [rfl, h.elim]
  | succ q ih =>
    cases A with
    | ret a => exact ih (A := .ret a) (by simp)
    | ask w k => exact ih (h (O w))

/-- In each of `U` steps, a circuit asks the oracle about all the prefixes of some string of `U` bits. -/
abbrev Answers (U : ℕ) : Type := Fin U → Fin (U + 1) → F2

/-- The tree that is left after `i` steps, according to these answers. -/
def Answers.follow {U : ℕ} (a : Answers U) (A : QueryAlg (List Bool) Bool α) : ℕ → QueryAlg (List Bool) Bool α
  | 0 => A
  | i + 1 => descend (fun w => if h : i < U ∧ w.length < U + 1 then F2.toBool (a ⟨i, h.1⟩ ⟨w.length, h.2⟩) else false)
      (a.follow A i)

end Trees

/-- **A hint turns few queries into a small circuit.** -/
theorem exists_hint_of_hasQueries [Faithful X] {f : X → Oracle → F2} {U : ℕ} (few : ∀ x, HasQueries (f x) U)
    (narrow : len X ≤ U) (room : 2 * (U + 1) ^ 2 ≤ H) :
    ∃ hint, ∀ O, HasHint O H hint → HasCircWith O.gates (fun x => f x (cut U O)) (H ^ 3) := by
  choose A budget run using few
  -- Given the input and the answers so far, the hint supplies the bits of the questions and the output.
  obtain ⟨hint, easy⟩ := exists_hint (H := H) (X := X × Answers U) (ι := Option (Fin U × Fin U))
    (fun p j => j.elim ((p.2.follow (A p.1) U).run default) fun j => firstBits U (nextQuestion (p.2.follow (A p.1) j.1)) j.2)
    (by simp only [len_prod, len_fun, len_F2, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; linarith)
  refine ⟨hint, fun O has => ?_⟩
  let node (x : X) (i : ℕ) := (descend (cut U O))^[i] (A x)
  let prefixes (v : Str U) (k : Fin (U + 1)) : F2 := F2.ofBool (O ((word v).take k))
  let answers (i : ℕ) (x : X) : Answers U := fun t => if t < i then prefixes (firstBits U (nextQuestion (node x t))) else 0
  have follows (x : X) {i t : ℕ} (le : t ≤ i) (hi : i ≤ U) : (answers i x).follow (A x) t = node x t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Answers.follow, ih (by omega)]
      refine (descend_congr ?_).trans (iterate_succ_apply' ..).symm
      by_cases short : (nextQuestion (node x t)).length ≤ U
      · simp [answers, prefixes, cut, short, Nat.lt_succ_iff, word_firstBits, show t < i from le, show t < U by omega]
      · simp [cut, short, Nat.lt_succ_iff]
  have asking : HasCircWith O.gates prefixes (H * H) := by
    refine (HasCircWith.pi_const (s := U) fun k => ?_).mono
      (Nat.mul_le_mul (by rw [Fintype.card_fin]; nlinarith) (by nlinarith))
    have le : k.val ≤ U := Nat.le_of_lt_succ k.2
    refine ((hasCircWith_ask (v := fun (v : Str U) i => v (i.castLE le)) (by fun_prop)).mono le).congr fun v => ?_
    exact congrArg (F2.ofBool <| O ·) (List.ext_getElem (by simpa using le) fun i _ _ => by simp [word])
  have circuit (i : ℕ) (hi : i ≤ U) : HasCircWith O.gates (answers i) (2 * i * (H * H)) := by
    induction i with
    | zero => exact (IsProj.const 0).with.congr fun x => funext fun t => ite_eq_right t.val.not_lt_zero
    | succ i ih =>
      have question := (easy O has).proj_comp (g := fun out j => out (some (⟨i, hi⟩, j))) (by fun_prop)
      have store := (asking.comp question).share (IsProj.with (s := 0)
        (f := fun (p : (X × Answers U) × (Fin (U + 1) → F2)) (t : Fin U) => if t.val = i then p.2 else p.1.2 t)
        (by fun_prop))
      refine (((ih (by omega)).share store).mono (le_of_eq (by ring))).congr fun x => funext fun t => ?_
      change _ = if t.val = i then prefixes (firstBits U (nextQuestion ((answers i x).follow (A x) i))) else answers i x t
      rw [follows x le_rfl (by omega)]
      by_cases h : t.val = i
      · subst h
        simp [answers]
      · simp only [answers, h, ite_false, show t.val < i + 1 ↔ t.val < i by omega]
  refine (((circuit U le_rfl).share ((easy O has).proj_comp (.apply none))).mono ?_).congr fun x => ?_
  · calc _ = H * H * (2 * U + 1) := by ring
      _ ≤ H * H * H := Nat.mul_le_mul_left _ (by nlinarith)
      _ = H ^ 3 := by ring
  · simp only [Option.elim_none, follows x le_rfl le_rfl, node, iterate_descend (budget x), QueryAlg.run_ret, run]

end PerfectCorrectness.Separation
