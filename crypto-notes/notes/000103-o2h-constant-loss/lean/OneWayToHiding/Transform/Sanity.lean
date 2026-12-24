import OneWayToHiding.Statements
import OneWayToHiding.Circuits.Programs

/-! # The definitions of the transform mean what they should -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
open scoped Classical
variable {a b : ℕ} {A : Attacker a b} {P : Scheme}

/-- The receiver gets the sender's key whenever the ciphertext is decrypted correctly. -/
theorem Transform.decaps_correct (T : Transform P) (G H pk sk seed) {m : P.M} (h : P.dec sk (P.enc pk m (G m)) = some m) :
    T.decaps G H pk sk seed (P.enc pk m (G m)) = H (T.accept m (P.enc pk m (G m))) := by simp [decaps, h]

/-! ## The two forms, written out -/

/-- Definitions 15.1 and 15.2. -/
theorem Attack.game_standard {K : Type} [Finite K] [Nonempty K] (X : Attack A (.standard P K)) (real : Bool) : X.game real =
    P.gen.ex fun (pk, sk) => (unif P.M).ex fun s => (unif (P.M → P.R)).ex fun G => (unif (P.M × P.C → K)).ex fun H =>
    (unif P.M).ex fun m => (unif K).ex fun uniformKey =>
      let challenge := P.enc pk m (G m)
      let decaps (c : P.C) : K := match P.dec sk c with
        | some m' => if P.enc pk m' (G m') = c then H (m', c) else H (s, c)
        | none => H (s, c)
      A.accepts (X.start pk challenge (if real then H (m, challenge) else uniformKey))
        (X.hash.oracle fun x : P.M × P.C => (some (G x.1), H x)) (X.decapsOracle challenge decaps) := rfl

/-- Corollary 15.7, with its independent functions H and J. -/
theorem Attack.game_messageOnly {K Seed : Type} [Finite K] [Nonempty K] [Finite Seed] [Nonempty Seed]
    (X : Attack A (.messageOnly P K Seed)) (real : Bool) : X.game real =
    P.gen.ex fun (pk, sk) => (unif Seed).ex fun s => (unif (P.M → P.R)).ex fun G => (unif (P.M → K)).ex fun H =>
    (unif (Seed × P.C → K)).ex fun J => (unif P.M).ex fun m => (unif K).ex fun uniformKey =>
      let challenge := P.enc pk m (G m)
      let decaps (c : P.C) : K := match P.dec sk c with
        | some m' => if P.enc pk m' (G m') = c then H m' else J (s, c)
        | none => J (s, c)
      A.accepts (X.start pk challenge (if real then H m else uniformKey))
        (X.hashOracle G (Sum.elim H J)) (X.decapsOracle challenge decaps) := by
  have two (φ : (P.M ⊕ Seed × P.C → K) → ℝ) :
      (unif _).ex φ = (unif (P.M → K)).ex fun H => (unif (Seed × P.C → K)).ex fun J => φ (Sum.elim H J) := by
    simp only [unif_fun]; exact congrArg (·.ex φ) (Law.pi_sumElim _)
  exact P.gen.ex_congr fun _ => (unif Seed).ex_congr fun _ => (unif (P.M → P.R)).ex_congr fun _ => two _

/-! ## The game can be won -/

/-- A scheme whose ciphertext is the message. -/
@[reducible] def plaintextScheme (n : ℕ) : Scheme where
  PK := Unit
  SK := Unit
  M := Bits n
  R := Unit
  C := Bits n
  gen := .pure ((), ())
  enc _ m _ := m
  dec _ c := some c

/-- Against it, one query wins: hash the ciphertext and compare with the key. For a key of one bit the advantage is 1/2. -/
theorem plaintextScheme_broken (n : ℕ) : ∃ (A : Attacker n 1) (X : Attack A (.standard (plaintextScheme n) Bool)),
    A.circuit.queries = 1 ∧ A.circuit.HasQueryDepth 1 ∧ A.Fits 0 (2 * (n + 1)) 128 ∧ X.ccaAdvantage = 1 / 2 := by
  let w := Function.Embedding.refl (Fin n ⊕ Fin 1)
  let A : Attacker n 1 := { Qubit := Fin n ⊕ Fin 1, circuit := [.query w], output := w (.inr 0) }
  have compares (c : Bits n) (key : Bool) (O side : Oracle n 1) :
      A.accepts (ket (Sum.elim c fun _ => key)) O side = if xor key (O c 0) then 1 else 0 := by
    show outcomeProb ((1 * (Operation.query w).op O side) *ᵥ ket _) (fun z => z (w (.inr 0)) = true) = _
    rw [one_mul, Operation.op_query, basisMap_mulVec_ket, outcomeProb_ket, answer_output]; rfl
  let X : Attack A (.standard (plaintextScheme n) Bool) :=
    ⟨fun _ c key => ket (Sum.elim c fun _ => key), fun _ _ _ => isState_ket _, ⟨fun z => (z, z), fun _ value _ => value.2⟩,
      ⟨id, fun _ key _ => key.getD false⟩⟩
  have game (real : Bool) : X.game real = if real then 0 else 1 / 2 := by
    have const {α : Type} (μ : Law α) {f : α → ℝ} {x : ℝ} (h : ∀ y, f y = x) : μ.ex f = x := (μ.ex_congr h).trans (μ.ex_const x)
    refine const _ fun _ => const _ fun _ => const _ fun _ => const _ fun (H : Bits n × Bits n → Bool) => const _ fun m => ?_
    refine ((unif Bool).ex_congr (ψ := fun key => if xor (if real then H (m, m) else key) (H (m, m)) then 1 else 0)
      fun key => compares m _ _ _).trans ?_
    cases real <;> cases H (m, m) <;> simp [ex_unif_bool]
  have fits : A.Fits 0 (2 * (n + 1)) 128 :=
    ⟨⟨0, [], le_rfl, by simp [A]⟩, by simp [A], le_rfl, by simp [A, Operation.cost]⟩
  exact ⟨A, X, rfl, .layer (L := [w]) (by simp), fits, by rw [Attack.ccaAdvantage, game, game]; simp⟩

theorem plaintextScheme_error (n : ℕ) : (plaintextScheme n).error = 0 := by simp [Scheme.error]

/-- The bound of Theorem 15.5 has force: for messages of 32 bits and this attacker, it gives the walk with n = 128 an
IND-CPA advantage of at least 1/63. -/
theorem TransformByWalk.plaintextScheme (walk : TransformByWalk) :
    ∃ (A : Attacker 32 1) (X : Attack A (.standard (plaintextScheme 32) Bool)) (E : ℕ → Extractor A),
      (∀ t, (E t).WithinSteps 0 66 128 7 t) ∧ ∀ m₁, 1 / 63 ≤ (plaintextScheme 32).cpaAdvantage
        (X.cpaReduction m₁ fun e => timeAverage 128 fun t => (E t).outputs e Set.univ) := by
  obtain ⟨A, X, queries, depth, fits, wins⟩ := plaintextScheme_broken 32
  obtain ⟨E, within, bound⟩ := walk 32 1 A 1 0 66 128 7 depth fits le_rfl le_rfl
  refine ⟨A, X, E, within, fun m₁ => ?_⟩
  have := bound _ _ X m₁
  have card : Nat.card (Bits 32) = 2 ^ 32 := by simp
  rw [wins, Transform.errorTerm, plaintextScheme_error, queries] at this
  generalize Scheme.cpaAdvantage _ _ = ε at this ⊢
  simp only [Transform.standard, card] at this
  norm_num at this
  linarith

/-- A scheme whose ciphertext is empty. -/
@[reducible] def blankScheme (n : ℕ) : Scheme where
  PK := Unit
  SK := Unit
  M := Bits n
  R := Unit
  C := Unit
  gen := .pure ((), ())
  enc _ _ _ := ()
  dec _ _ := none

/-- It hides the message from everyone, and its correctness error is 1. -/
theorem blankScheme_hides (n : ℕ) : (∀ B, (blankScheme n).cpaAdvantage B = 0) ∧ (blankScheme n).error = 1 :=
  ⟨fun B => by simp [Scheme.cpaAdvantage], by simp [Scheme.error]⟩

/-! ## The reductions' numbers are probabilities -/

namespace Attack
variable {T : Transform P} (X : Attack A T) (E : Extractor A) (pk : P.PK) (c : P.C) (messages : Finset P.M)

theorem cpaReduction_accepts_mem (m₁ : P.M) {reports : Environment A → ℝ} (h : ∀ e, 0 ≤ reports e ∧ reports e ≤ 1) (state) :
    0 ≤ (X.cpaReduction m₁ reports).accepts state c ∧ (X.cpaReduction m₁ reports).accepts state c ≤ 1 := by
  show 0 ≤ X.simulate state.1 c false (· = state.2) reports ∧ X.simulate state.1 c false (· = state.2) reports ≤ 1
  constructor
  · iterate 4 refine Law.ex_nonneg _ _ fun _ => ?_
    exact (h _).1
  · iterate 4 refine Law.ex_le_const _ fun _ => ?_
    exact (h _).2

theorem sum_outputs_le_one (e : Environment A) : ∑ m ∈ messages, E.outputs e (X.queriesAt m) ≤ 1 := by
  refine le_trans ?_ (E.outputs_le_one {z | ∃ m ∈ messages, z ∈ X.queriesAt m} e)
  induction messages using Finset.induction_on with
  | empty => exact E.outputs_nonneg ..
  | insert m messages new ih =>
    have union : {z | ∃ m' ∈ insert m messages, z ∈ X.queriesAt m'} = X.queriesAt m ∪ {z | ∃ m ∈ messages, z ∈ X.queriesAt m} := by
      ext; simp
    have disjoint : Disjoint (X.queriesAt m) {z | ∃ m ∈ messages, z ∈ X.queriesAt m} :=
      Set.disjoint_left.2 fun z h ⟨m', mem, h'⟩ => new (Option.some.inj (Eq.trans (Eq.symm h') h) ▸ mem)
    rw [Finset.sum_insert new, union]
    refine (add_le_add le_rfl ih).trans_eq ?_
    simp only [Extractor.outputs, Program.outputs_union _ _ _ disjoint, Law.ex_add]

/-- The attackers against one-wayness output at most one message. -/
theorem sum_guessReduction_le_one : ∑ m ∈ messages, X.guessReduction E pk c m ≤ 1 := by
  simp only [guessReduction, simulate, ← Law.ex_sum]
  iterate 4 refine Law.ex_le_const _ fun _ => ?_
  exact X.sum_outputs_le_one ..

theorem sum_findReduction_le_one : ∑ m ∈ messages, X.findReduction E pk c m ≤ 1 := by
  simp only [findReduction, simulate, ← Law.ex_sum]
  iterate 5 refine Law.ex_le_const _ fun _ => ?_
  exact X.sum_outputs_le_one ..

end Attack
end OneWayToHiding
