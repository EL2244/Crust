import EvaluationWithoutOT.OneOracle.Efficient
import EvaluationWithoutOT.OneOracle.Goals

/-!
# An efficient protocol has a short description and reads little

This is all that we use about efficient protocols and adversaries. Short descriptions allow a union bound, and an
algorithm that reads little of the oracle is one to which the bounds on queries apply.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared
open Cryptography (QueryAlg)

variable {α β Q R X Y : Type} {n n' : ℕ} {O O' : Oracle}

/-! ## Reading little -/

/-- `g` is computed with at most `n` queries, each of at most `n` bits. -/
def Reads (n : ℕ) (g : Oracle → β) : Prop := Queryable {z : BitString | z.length ≤ n} n g

def AgreeUpTo (n : ℕ) (O O' : Oracle) : Prop := Set.EqOn O O' {z | z.length ≤ n}

theorem Reads.mono {g : Oracle → β} (h : Reads n g) (le : n ≤ n') : Reads n' g :=
  Queryable.mono h (fun _ hz => le_trans hz le) le

theorem Reads.eq {g : Oracle → β} (h : Reads n g) (agree : AgreeUpTo n O O') : g O = g O' := by
  obtain ⟨A, hA, e⟩ := h
  rw [← e, ← e]
  exact QueryAlg.run_congr fun z hz => agree (hA.mem_of_asked hz)

/-! ## There are countably many machines -/

deriving instance Countable for Move
deriving instance Countable for TuringMachine.Action
deriving instance Countable for TuringMachine

/-- An oracle machine, given by the machines that compute its number of questions, its questions and its output. -/
def Machine : Type := TuringMachine × TuringMachine × TuringMachine
deriving Countable

/-- Any numbering will do, since a machine adds only a constant to the length of a description. -/
instance : Coded Machine := .comap _ (Countable.exists_injective_nat Machine).choose_spec

section
variable [Coded α] [Coded β] [Nonempty β]

def computedBy (M : TuringMachine) (x : α) : β := Classical.epsilon fun y => ∃ t, M.Outputs (encode x) (encode y) t

theorem exists_computedBy {f : α → β} (h : PolyTime f) : ∃ M, ∀ x, computedBy M x = f x := by
  obtain ⟨M, c, hM⟩ := h
  refine ⟨M, fun x => ?_⟩
  obtain ⟨t, ht⟩ := Classical.epsilon_spec (p := fun y : β => ∃ t, M.Outputs (encode x) (encode y) t) ⟨f x, _, hM x⟩
  exact encode_injective (ht.unique (hM x))

def Machine.run (M : Machine) : Oracle → α → β :=
  OracleAlgorithm.run ⟨computedBy M.1, fun x l => computedBy M.2.1 (x, l), fun x l => computedBy M.2.2 (x, l)⟩

theorem exists_machine {g : α → β} (h : PolyTimeWith O g) :
    ∃ (M : Machine) (b : ℕ → ℕ), PolyBounded b ∧ M.run O = g ∧
      ∀ (x : α) n, codeLength x ≤ n → Reads (b n) fun O => (M.run O x : β) := by
  obtain ⟨A, hA, rfl, -⟩ := h
  obtain ⟨M₁, h₁⟩ := exists_computedBy hA.rounds
  obtain ⟨M₂, h₂⟩ := exists_computedBy hA.query
  obtain ⟨M₃, h₃⟩ := exists_computedBy hA.output
  obtain ⟨a, ha, few⟩ := exists_output_bound hA.rounds
  obtain ⟨c, short⟩ := hA.short
  have e : (Machine.run (M₁, M₂, M₃) : Oracle → α → β) = A.run := by simp only [Machine.run, funext h₁, h₂, h₃]
  refine ⟨(M₁, M₂, M₃), fun n => a n + (n + 1) ^ c, by fun_prop, by rw [e], fun x n le => ?_⟩
  -- The bound on the questions holds for every list of answers that is not too long.
  have answers (k : ℕ) (hk : k ≤ A.rounds x) :
      Queryable {z : BitString | z.length ≤ a n + (n + 1) ^ c} k fun O : Oracle => A.answers O x k := by
    induction k with
    | zero => exact .const _
    | succ k ih =>
      refine ((ih (by omega)).bind (g := fun l (O : Oracle) => l ++ [O (A.query x (l.take k))]) fun l =>
        (Queryable.query ?_).map fun r => l ++ [r]).congr fun O => ?_
      · grw [Set.mem_ofPred_eq, (length_lt_codeLength _).le, short x _ (by grind), le]
        exact le_add_self
      · rw [List.take_of_length_le (A.length_answers O x k).le]; rfl
  have := few x n le
  rw [codeLength_unary] at this
  rw [e]
  exact ((answers _ le_rfl).map (A.output x)).of_le (by dsimp only; omega)

/-- A machine with its security parameter and its advice. -/
abbrev Program := Machine × ℕ × BitString

def Program.run (p : Program) (O : Oracle) (x : α) : β := p.1.run O (p.2.1, p.2.2, x)

theorem Efficient.exists_program {m : Model} {f : ℕ → α → β} (h : Efficient m O f) {n : ℕ → ℕ} (hn : PolyBounded n) :
    ∃ (p : ℕ → Program) (b : ℕ → ℕ), PolyBounded b ∧ (m = .uniform → ∃ M, ∀ κ, p κ = (M, κ, [])) ∧
      ∀ κ, Program.run (p κ) O = f κ ∧ codeLength (p κ) ≤ b κ ∧
        ∀ x : α, codeLength x ≤ n κ → Reads (b κ) fun O => (Program.run (p κ) O x : β) := by
  obtain ⟨s, hs, uniform, g, advice, hg, hf⟩ : ∃ s, PolyBounded s ∧ (m = .uniform → ∀ κ, s κ = 0) ∧ WithAdvice O s f :=
    match m, h with
    | .uniform, h => ⟨_, .const 0, fun _ _ => rfl, h⟩
    | .nonuniform, ⟨s, hs, h⟩ => ⟨s, hs, nofun, h⟩
  obtain ⟨M, b, hb, rfl, reads⟩ := exists_machine hg
  refine ⟨fun κ => (M, κ, advice κ), fun κ => codeLength M + 2 * κ + 4 * s κ + 4 + b (2 * κ + 4 * s κ + n κ + 4),
    by fun_prop, fun e => ⟨M, fun κ => ?_⟩, fun κ => ?_⟩
  · simpa [uniform e] using (hf κ).1
  · have := codeLength_bitString (hf κ).1
    refine ⟨funext fun x => ((hf κ).2 x).symm, ?_, fun x hx => (reads (κ, advice κ, x) _ ?_).mono (Nat.le_add_left ..)⟩
    all_goals simp only [codeLength_mk, codeLength_unary]; omega

end

/-! ## Descriptions of protocols -/

/-- A program for each of the four parts of a protocol. -/
abbrev Description := Program × Program × Program × Program

def Description.protocol (d : Description) (O : Oracle) : Protocol Bool :=
  ⟨Program.run d.1 O (), Program.run d.2.1 O (), fun p v => Program.run d.2.2.1 O (p, v),
    fun p v => Program.run d.2.2.2 O (p, v)⟩

def Description.uniform (M : Machine × Machine × Machine × Machine) (κ : ℕ) : Description :=
  ((M.1, κ, []), (M.2.1, κ, []), (M.2.2.1, κ, []), (M.2.2.2, κ, []))

/-- The description has at most `n` bits, and its programs read at most `n` on the views that fit `P`. -/
structure Description.HasSize (d : Description) (P : Protocol Bool) (n : ℕ) : Prop where
  short : codeLength d ≤ n
  rounds_le : P.rounds ≤ n
  length_le : P.length ≤ n
  rounds : Reads n fun O => (d.protocol O).rounds
  length : Reads n fun O => (d.protocol O).length
  say : ∀ p (v : View), v.Fits P → Reads n fun O => (d.protocol O).say p v
  output : ∀ p (v : View), v.Fits P → Reads n fun O => (d.protocol O).output p v

theorem Protocol.IsEfficient.exists_description {m : Model} {P : ℕ → Protocol Bool} (h : Protocol.IsEfficient m O P) :
    ∃ (d : ℕ → Description) (b : ℕ → ℕ), PolyBounded b ∧ (m = .uniform → ∃ M, d = Description.uniform M) ∧
      ∀ κ, (d κ).protocol O = P κ ∧ ∀ n ≥ b κ, (d κ).HasSize (P κ) n := by
  obtain ⟨s, hs, size⟩ : ∃ s, PolyBounded s ∧ ∀ κ, s κ = (P κ).rounds + (P κ).length + 2 :=
    ⟨_, (h.rounds.polyBounded.add h.length.polyBounded).add (.const 2), fun _ => rfl⟩
  have hn : PolyBounded fun κ => 4 * (s κ + 2) ^ 2 + 4 := by fun_prop
  have fits (κ : ℕ) (p : Party) (v : View) (hv : v.Fits (P κ)) : codeLength (p, v) ≤ 4 * (s κ + 2) ^ 2 + 4 := by
    have := size κ
    have h₁ := codeLength_view (n := s κ) (hv.input.trans (by omega)) (hv.tape.trans (by omega))
      (hv.rounds.trans (by omega)) fun m hm => (hv.messages m hm).trans (by omega)
    have h₂ := codeLength_bit p
    rw [codeLength_mk]
    omega
  obtain ⟨p₁, b₁, hb₁, u₁, h₁⟩ := h.rounds.exists_program (.const (codeLength ()))
  obtain ⟨p₂, b₂, hb₂, u₂, h₂⟩ := h.length.exists_program (.const (codeLength ()))
  obtain ⟨p₃, b₃, hb₃, u₃, h₃⟩ := h.say.exists_program hn
  obtain ⟨p₄, b₄, hb₄, u₄, h₄⟩ := h.output.exists_program hn
  refine ⟨fun κ => (p₁ κ, p₂ κ, p₃ κ, p₄ κ), fun κ => b₁ κ + b₂ κ + b₃ κ + b₄ κ + s κ + 3, by fun_prop,
    fun e => ?_, fun κ => ?_⟩
  · obtain ⟨⟨M₁, e₁⟩, ⟨M₂, e₂⟩, ⟨M₃, e₃⟩, M₄, e₄⟩ := And.intro (u₁ e) (And.intro (u₂ e) (And.intro (u₃ e) (u₄ e)))
    exact ⟨(M₁, M₂, M₃, M₄), funext fun κ => by simp only [Description.uniform, e₁, e₂, e₃, e₄]⟩
  obtain ⟨e₁, s₁, r₁⟩ := h₁ κ
  obtain ⟨e₂, s₂, r₂⟩ := h₂ κ
  obtain ⟨e₃, s₃, r₃⟩ := h₃ κ
  obtain ⟨e₄, s₄, r₄⟩ := h₄ κ
  have := size κ
  refine ⟨by simp only [Description.protocol, e₁, e₂, e₃, e₄], fun n hn => ?_⟩
  dsimp only at hn
  exact ⟨by rw [codeLength_mk (p₁ κ), codeLength_mk (p₂ κ), codeLength_mk (p₃ κ)]; omega, by omega, by omega,
    (r₁ () le_rfl).mono (by omega), (r₂ () le_rfl).mono (by omega),
    fun p v hv => (r₃ _ (fits κ p v hv)).mono (by omega), fun p v hv => (r₄ _ (fits κ p v hv)).mono (by omega)⟩

end EvaluationWithoutOT
