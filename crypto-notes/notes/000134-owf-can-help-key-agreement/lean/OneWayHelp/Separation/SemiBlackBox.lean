import OneWayHelp.Separation.Puzzles
import OneWayHelp.Separation.Hiding
import OneWayHelp.Machines.Random
import OneWayHelp.Statements

/-!
# One oracle relative to which the helper is secure and nothing built from it is

Proposition 13.2 and Theorem 5.1(c). The attack on a construction at the length `ℓ` is hidden at a security parameter
just beyond the construction's reach. An adversary with a larger polynomial running time looks it up with one query.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Shared Filter

/-- The adversary that looks up its answer for the length `ℓ` in the table hidden at the parameter `K ℓ`. -/
def Puzzle.lookUp (P : Puzzle) (K : ℕ → Param) (Z : ∀ κ, Helper κ) (ℓ : ℕ) : P.Y ℓ → P.K ℓ :=
  throughCodes (P.blank ℓ) fun m => ((Z (K ℓ)).dec (0, 0, m)).getD 0

theorem Puzzle.lookUp_efficient (P : Puzzle) {K : ℕ → Param} (hK : PTime enc K) (blank : PTime enc P.blank)
    (presentable : Presentable fun ℓ => P.Y ℓ → P.K ℓ) : BlackBoxPPT fun Z ℓ => Law.pure (P.lookUp K Z ℓ) := by
  have recognized : Recognized enc P.K := presentable.answer
  have question : PTime (ext enc P.Y) fun p =>
      ((0, 0, padCode _ p.2) : KeyA (K p.1) × PublicKey (K p.1) × Reply (K p.1)) := by polytime
  have answer : PTime (ext enc fun ℓ => Option (KeyB (K ℓ))) fun p => unpadCode (P.blank p.1) (p.2.getD 0) := by
    polytime
  let e (p : (∀ κ, Helper κ) × ℕ) : Tree := enc p.2
  have layer := ((shortAnswers_helper.offers e Prod.fst).apply (hK.pull Prod.snd .self)).weaken fun p => P.Y p.2
  have offers : Offers e (fun p => P.lookUp K p.1 p.2) fun p => ask p.1 :=
    (layer.dec (question.pull (fun q : Σ p : (∀ κ, Helper κ) × ℕ, P.Y p.2 => ⟨q.1.2, q.2⟩) .self)).apply
      (fun q b => unpadCode (P.blank q.1.2) (b.getD 0))
      (answer.pull (fun r : Σ q : Σ p : (∀ κ, Helper κ) × ℕ, P.Y p.2, Option (KeyB (K q.1.2)) => ⟨r.1.1.2, r.2⟩)
        (PTree.self.fst.fst.node PTree.self.snd))
  exact shortAnswers_helper.blackBoxPPT presentable (.pure offers)

/-- The helper with its hidden tables is made cheaply. -/
theorem cheap_hide (active : Param → Bool) :
    Cheap (fun p : Σ j : Stage, Str j.size => p.1.size) fun Z t => hide Z.toHelper (actual active t) := by
  refine ⟨fun n => n ^ 5 + n + 1, by fun_prop, fun n x short => ?_⟩
  rcases ask_hide x with same | ⟨m, f, hidden⟩
  · exact ((Reads.helper x).mono (Nat.le_add_left ..)).congr fun _ _ => (same ..).symm
  · have le := (param_le_size x).trans short
    have le' := Nat.pow_le_pow_left le 5
    exact ((((reads_actual active x.1 m).map f).mono (by dsimp only; omega)).mono_allowed
      fun _ h => h.trans (by dsimp only; omega)).congr fun _ _ => (hidden ..).symm

/-- There is a secure implementation that gives away the solutions of countably many puzzles, each at infinitely many
lengths. -/
theorem exists_hiding_world {I : Type} [Countable I] (P : I → Puzzle) :
    ∃ Z, helper.Implements Z ∧ helper.SecureRelativeTo Z Z ∧ ∀ i d, ∃ K : ℕ → Param, PTime enc K ∧
      ∃ᶠ ℓ : ℕ in atTop, Solves (1 / (ℓ : ℝ) ^ d) ((P i).draw Z ℓ) ((P i).lookUp K Z ℓ) := by
  choose b budget using fun i : I × ℕ => (P i.1).exists_budget i.2
  let K (i : I × ℕ) (ℓ : ℕ) : Param := .ceil (b i ℓ + 1)
  have beyond (i : I × ℕ) (ℓ : ℕ) : b i ℓ < (K i ℓ).val := Param.le_ceil _
  obtain ⟨S⟩ := exists_schedule (K := K) (fun i ℓ => (((budget i).large ℓ).trans (beyond i ℓ)).le) horizon_tendsto
  let active (κ : Param) : Bool := (S.task κ).isSome
  let μ (j : Stage) : (∀ κ, Helper κ) → Law (Str j.size × Str j.size) :=
    (S.task j.1).elim (fun _ => .pure 0) fun task Z => (P task.1.1).padded (hide Z j.2.extend) task.2 j.size
  have small (j : Stage) : HasSize j.size (μ j) := by
    simp only [μ]
    rcases task : S.task j.1 with _ | ⟨i, ℓ⟩
    · exact .const ..
    · exact (((budget i).size ℓ _).hide _).mono ((S.param task ▸ beyond i ℓ).le.trans (Nat.le_self_pow (by omega) _))
  obtain ⟨Z, t, accurate, solved, secure⟩ := exists_world μ small Stage.few _ (cheap_hide active)
  refine ⟨hide Z.toHelper (actual active t), implements_hide accurate _, secure, fun i d =>
    ⟨K (i, d), ptime_ceil (by have := (budget (i, d)).time; polytime), ?_⟩⟩
  refine ((S.often (i, d)).and_eventually (eventually_gt_atTop 0)).mono fun ℓ ⟨task, pos⟩ => ?_
  have below := beyond (i, d) ℓ
  rw [Puzzle.lookUp]
  generalize K (i, d) ℓ = κ at task below
  let past := Hidden.past (actual active t) (horizon κ)
  -- Within the construction's reach, nothing is hidden beyond the past.
  have reach (κ' : Param) (le : κ'.val ≤ b (i, d) ℓ) : actual active t κ' = past.extend κ' := by
    rw [Hidden.extend_past]
    split_ifs with early
    · rfl
    · funext y
      rw [actual, ite_eq_right fun on => early (S.sparse (by rw [task]; rfl) on (le.trans_lt below)).le]
      rfl
  have puzzle : (P i).padded (hide Z.toHelper (actual active t)) ℓ (κ.val ^ 5) = μ ⟨κ, past⟩ Z.toHelper := by
    simp only [μ, task]
    exact ((budget (i, d)).size ℓ _).congr fun κ' le => by simp only [hide, reach κ' le]
  have table (m : Reply κ) : ((hide Z.toHelper (actual active t) κ).dec (0, 0, m)).getD 0 = t ⟨⟨κ, past⟩, m⟩ := by
    simp only [hide, ite_true, Option.getD_some]
    rw [actual, ite_eq_left (by simp only [active, task, Option.isSome_some])]
    rfl
  refine (budget (i, d)).solves pos (below.le.trans (Nat.le_self_pow (by omega) _)) ?_
  rw [puzzle, funext table]
  exact solved ⟨κ, past⟩

/-- **Proposition 13.2.** -/
theorem separatingOracle : SeparatingOracle := by
  have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ∀ ℓ, Str ℓ → Str ℓ)
    (ask_injective_family fun _ => Function.injective_id)
  have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ℕ → Exchange)
    (ask_injective_family fun _ => ask_injective_exchange)
  obtain ⟨Z, valid, secure, solved⟩ := exists_hiding_world <| Sum.elim
    (fun C : {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → Str ℓ // BlackBox C} => Puzzle.inversion C.2)
    fun C : {C : (∀ κ, Helper κ) → ℕ → Exchange // BlackBox C} => Puzzle.eavesdropping C.2
  refine ⟨Z, valid, secure, fun C efficient oneWay => ?_, fun ε range C efficient agree secret => ?_⟩
  · obtain ⟨K, time, solves⟩ := solved (.inl ⟨C, efficient⟩) 1
    exact oneWay _ ((Puzzle.inversion efficient).lookUp_efficient time (by dsimp only; polytime)
      presentable_functions) 1 <| (solves.and_eventually eventually_inverts).mono fun _ h => h.2 h.1
  · obtain ⟨d, guessed⟩ := range.eventually_guessed
    obtain ⟨K, time, solves⟩ := solved (.inr ⟨C, efficient⟩) d
    exact secret _ ((Puzzle.eavesdropping efficient).lookUp_efficient time (.const []) presentable_eavesdroppers) d <|
      (solves.and_eventually guessed).mono fun ℓ h => h.2 (agree ℓ) h.1

/-- **Theorem 5.1(c).** -/
theorem noSemiBlackBoxReduction : NoSemiBlackBoxReduction := by
  obtain ⟨Z, valid, secure, noFunction, noAgreement⟩ := separatingOracle
  refine ⟨fun reduction => ?_, fun ε range reduction => ?_⟩
  · obtain ⟨C, efficient, -, preserves⟩ := reduction Z valid
    exact noFunction C efficient (preserves secure)
  · obtain ⟨C, efficient, agree, preserves⟩ := reduction Z valid
    exact noAgreement ε range C efficient agree (preserves secure)

end OneWayHelp
