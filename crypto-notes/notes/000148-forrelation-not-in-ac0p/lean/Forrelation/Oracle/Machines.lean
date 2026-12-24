import Forrelation.Definitions
import Shared.Complexity.Boolean.GateSets
import Shared.Complexity.Classes.Oracle
import Shared.LinearAlgebra.Growth

/-!
# Oracle machines as circuits

A machine is taken to be just the map from its oracle to the language that it then decides. It is *shallow* if its answer on
each input is computed from the bits of the oracle by an AC⁰[p] circuit of constant depth and size `2 ^ poly`. Following
Furst, Saxe and Sipser, a polynomial-time machine is shallow because it is a DNF. A quantifier is also a machine, whose
oracle is the predicate behind it, and it is a single gate. Finally, shallow machines can be composed.
-/

noncomputable section
namespace Forrelation
open Complexity Finset Shared

open Classical in
/-- The property `E` of an oracle is decided by an AC⁰[p] circuit of depth `h` and size `2 ^ s`, whose inputs are the
answers to at most `2 ^ s` questions of length at most `s`. -/
def HasOracleCircuit (p : ℕ) (E : Lang → Prop) (s h : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (question : J → List Bool) (f : (J → Bool) → Bool),
    Fintype.card J ≤ 2 ^ s ∧ (∀ j, (question j).length ≤ s) ∧ InSizeDepth (.andOrMod p) f (2 ^ s) h ∧
      ∀ O, E O ↔ f (fun j => decide (question j ∈ O)) = true

/-- An oracle machine, given by the language that it decides with each oracle. -/
abbrev Machine : Type := Lang → Lang

/-- The answers of `M` have AC⁰[p] circuits of constant depth and size `2 ^ poly`. -/
def Shallow (p : ℕ) (M : Machine) : Prop :=
  ∃ (h : ℕ) (s : ℕ → ℕ), PolyBounded s ∧ ∀ x, HasOracleCircuit p (x ∈ M ·) (s x.length) h

variable {p s s' h h' : ℕ} {E : Lang → Prop} {M M' : Machine}

/-! ## Composition -/

section Gates
variable {ι κ : Type} [Fintype κ] {F : κ → (ι → Bool) → Bool} {b : ℕ}

theorem card_mul_two_pow_lt (few : Fintype.card κ ≤ 2 ^ b) : Fintype.card κ * 2 ^ s < 2 ^ (b + s + 1) :=
  ((Nat.mul_le_mul_right _ few).trans (pow_add ..).ge).trans_lt (Nat.pow_lt_pow_succ one_lt_two)

theorem inSizeDepth_any_two_pow (few : Fintype.card κ ≤ 2 ^ b) (small : ∀ k, InSizeDepth .andOr (F k) (2 ^ s) h) :
    InSizeDepth .andOr (fun x => decide (∃ k, F k x = true)) (2 ^ (b + s + 1)) (h + 1) :=
  (InSizeDepth.any (F := fun x k => F k x) small).mono (card_mul_two_pow_lt few) le_rfl

theorem inSizeDepth_all_two_pow (few : Fintype.card κ ≤ 2 ^ b) (small : ∀ k, InSizeDepth .andOr (F k) (2 ^ s) h) :
    InSizeDepth .andOr (fun x => decide (∀ k, F k x = true)) (2 ^ (b + s + 1)) (h + 1) :=
  (InSizeDepth.all (F := fun x k => F k x) small).mono (card_mul_two_pow_lt few) le_rfl

end Gates

theorem HasOracleCircuit.mono (circuit : HasOracleCircuit p E s h) (le : s ≤ s') : HasOracleCircuit p E s' h := by
  obtain ⟨J, _, question, f, few, short, small, correct⟩ := circuit
  have pow : 2 ^ s ≤ 2 ^ s' := Nat.pow_le_pow_right two_pos le
  exact ⟨J, _, question, f, few.trans pow, fun j => (short j).trans le, small.mono pow le_rfl, correct⟩

/-- Each question of a circuit is answered by another circuit. -/
theorem HasOracleCircuit.comp (outer : HasOracleCircuit p E s h)
    (inner : ∀ y : List Bool, y.length ≤ s → HasOracleCircuit p (y ∈ M ·) s' h') :
    HasOracleCircuit p (fun O => E (M O)) (s + s' + 1) (h' + h) := by
  classical
  obtain ⟨J, _, question, f, few, short, small, correct⟩ := outer
  choose J' _ question' f' few' short' small' correct' using fun j => inner (question j) (short j)
  have room : Fintype.card J * 2 ^ s' + 2 ^ s ≤ 2 ^ (s + s' + 1) := by
    rw [pow_succ, mul_two, pow_add]
    exact add_le_add (Nat.mul_le_mul_right _ few) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  refine ⟨Σ j, J' j, inferInstance, fun j => question' j.1 j.2, fun a => f fun j => f' j fun i => a ⟨j, i⟩, ?_,
    fun j => (short' _ _).trans (by omega), (small.comp (.pi fun j => (small' j).rename _)).mono room le_rfl, fun O => ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun j _ => few' j).trans (le_trans (by simp) room)
  · simp only [correct, correct', Bool.decide_eq_true]

/-- A shallow machine stays shallow when its oracle is the language of another. -/
theorem Shallow.comp (outer : Shallow p M) (inner : Shallow p M') : Shallow p fun O => M (M' O) := by
  obtain ⟨h, s, poly, circuit⟩ := outer
  obtain ⟨h', s', poly', circuit'⟩ := inner
  obtain ⟨t, poly', monotone, le⟩ := poly'.exists_monotone
  exact ⟨h' + h, fun n => s n + t (s n) + 1, (poly.add (poly'.comp poly)).add (by fun_prop), fun x =>
    (circuit x).comp fun y short => (circuit' y).mono ((le _).trans (monotone short))⟩

/-! ## Polynomial time is a DNF -/

/-- A deterministic algorithm that decides a language by asking questions about another. -/
abbrev Decider : Type := OracleAlgorithm (List Bool) (List Bool) Bool Bool

open Classical in
/-- The language that `A` decides with the oracle `O`. -/
def Decider.machine (A : Decider) : Machine := fun O => {x | A.run (fun y => decide (y ∈ O)) x = true}

theorem exists_string_iff {n : ℕ} {E : List Bool → Prop} : (∃ y, y.length = n ∧ E y) ↔ ∃ y : Fin n → Bool, E (List.ofFn y) :=
  ⟨by rintro ⟨y, rfl, h⟩; exact ⟨y.get, by rwa [List.ofFn_get]⟩, fun ⟨_, h⟩ => ⟨_, List.length_ofFn, h⟩⟩

/-- A list of answers is the true one if each of them answers the question to which the earlier ones lead. -/
theorem Decider.answers_eq_iff (A : Decider) (O : List Bool → Bool) (x : List Bool) : ∀ {t : ℕ} (a : Fin t → Bool),
    A.answers O x t = List.ofFn a ↔ ∀ i : Fin t, O (A.query x ((List.ofFn a).take i)) = a i
  | 0, a => by simp [OracleAlgorithm.answers]
  | t + 1, a => by
    have earlier (i : ℕ) (le : i ≤ t) : ((List.ofFn fun j : Fin t => a j.castSucc) ++ [a (Fin.last t)]).take i =
        (List.ofFn fun j : Fin t => a j.castSucc).take i :=
      List.take_append_of_le_length (by simpa using le)
    rw [OracleAlgorithm.answers, List.ofFn_succ_last, List.append_singleton_inj, Fin.forall_fin_succ']
    simp only [Fin.val_castSucc, Fin.val_last, earlier _ Fin.is_le', earlier t le_rfl, ← A.answers_eq_iff O x]
    exact and_congr_right fun same => by rw [same, List.take_of_length_le (by simp)]

/-- The machine accepts if some accepting list of answers is the true one. -/
theorem Decider.hasOracleCircuit (A : Decider) {x : List Bool} (few : 2 * A.rounds x + 1 ≤ s)
    (short : ∀ l, l.length < A.rounds x → (A.query x l).length ≤ s) : HasOracleCircuit p (x ∈ A.machine ·) s 2 := by
  classical
  have term (a : {a : Fin (A.rounds x) → Bool // A.output x (List.ofFn a) = true}) :=
    (inSizeDepth_forall a.1 false).rename fun i => (a.1, i)
  have dnf := inSizeDepth_any_two_pow (b := A.rounds x) (s := 0) ((Fintype.card_subtype_le _).trans (by simp)) term
  refine ⟨_, inferInstance, fun j => A.query x ((List.ofFn j.1).take j.2), _, ?_, fun j => short _ (by simp),
    (dnf.mono_gates fun _ => GateSet.andOr.andOrMod).mono (Nat.pow_le_pow_right two_pos (by omega)) le_rfl, fun O => ?_⟩
  · calc _ = 2 ^ A.rounds x * A.rounds x := by simp
      _ ≤ 2 ^ A.rounds x * 2 ^ A.rounds x := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ ≤ 2 ^ s := (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  · obtain ⟨a, true_answers⟩ : ∃ a : Fin (A.rounds x) → Bool, A.answers (decide <| · ∈ O) x (A.rounds x) = List.ofFn a :=
      exists_string_iff.1 ⟨_, A.length_answers .., rfl⟩
    simp only [Bool.false_xor, decide_eq_true_eq, ← A.answers_eq_iff (fun y => decide (y ∈ O)) x]
    simp [Decider.machine, OracleAlgorithm.run, true_answers]

theorem codeLength_string (x : List Bool) : x.length ≤ codeLength x ∧ codeLength x ≤ 4 * x.length + 1 := by
  have short := size_enc_list_le (l := x) (k := 3) fun b _ => by cases b <;> decide
  rw [codeLength_eq]
  exact ⟨(length_lt_size_enc x).le, by omega⟩

theorem Decider.shallow {A : Decider} (fast : A.IsPolyTime) : Shallow p A.machine := by
  obtain ⟨a, few⟩ := PBound.le_poly_length (x := fun x => x) fast.rounds.ptime.pbound
  obtain ⟨c, short⟩ := fast.short
  refine ⟨2, fun n => 2 * poly a n + 1 + (4 * n + 2) ^ c, by unfold poly; fun_prop, fun x =>
    A.hasOracleCircuit (Nat.le_add_right_of_le (by linarith [few x])) fun l early => le_add_left ?_⟩
  exact (codeLength_string _).1.trans
    ((short x l early).trans (Nat.pow_le_pow_left (by linarith [(codeLength_string x).2]) c))

/-! ## Quantifiers -/

open Classical in
/-- A machine is shallow if it applies a small circuit to the answers for all pairs `(x, y)` with `y` of polynomial
length. -/
theorem shallow_of_quantifier {m s : ℕ → ℕ} (short : PolyBounded m) (poly : PolyBounded s)
    {f : ∀ n, ((Fin n → Bool) → Bool) → Bool} (small : ∀ n, InSizeDepth (.andOrMod p) (f n) (2 ^ s n) h)
    (correct : ∀ B x, x ∈ M B ↔ f (m x.length) (fun y => decide (encode (x, List.ofFn y) ∈ B)) = true) : Shallow p M := by
  refine ⟨h, fun n => s (m n) + (4 * n + 4 * m n + 3), (poly.comp short).add (by fun_prop), fun x =>
    ⟨_, inferInstance, fun y => encode (x, List.ofFn y), f (m x.length), ?_, fun y => ?_,
      (small _).mono (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)) le_rfl, fun B => correct B x⟩⟩
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right two_pos (by dsimp only; omega)
  · have pair : (encode (x, List.ofFn y)).length = codeLength x + codeLength (List.ofFn y) + 1 :=
      congrArg (· + 1) List.length_append
    have first := (codeLength_string x).2
    have second := (codeLength_string (List.ofFn y)).2
    simp only [List.length_ofFn, pair] at second ⊢
    omega

end Forrelation
