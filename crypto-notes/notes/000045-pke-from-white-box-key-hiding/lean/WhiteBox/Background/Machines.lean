import Shared.Complexity.Machines.Universal
import Shared.Cryptography.Ideal.Basic
import WhiteBox.Background.Power

/-!
# Machines as decision trees

There are only countably many machines, and on each input a machine with an oracle is a decision tree of polynomial cost.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Function Shared

/-! ## Counting machines -/

instance : Countable TuringMachine :=
  Surjective.countable (f := TuringMachine.ofString) fun M => M.exists_description.elim fun _ describes => ⟨_, describes []⟩

section
variable {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)]

theorem countable_polyTime : {f : ∀ a, β a | PolyTime f}.Countable := by
  simp only [PolyTime, Set.ofPred_exists, Set.countable_iUnion_iff]
  exact fun _ _ => Set.Subsingleton.countable fun _ hf _ hg => funext fun a => encode_injective ((hf a).unique (hg a))

instance : Countable {f : ∀ a, β a // PolyTime f} := countable_polyTime.to_subtype

end

instance {α β : Type} [Primcodable α] [Primcodable β] : Countable {f : α → β // Computable f} :=
  Injective.countable (β := {g : ℕ → ℕ // Computable g})
    (f := fun f => ⟨fun n => Encodable.encode ((Encodable.decode n).map f.1),
      Computable.encode.comp (Computable.decode.option_map (f.2.comp .snd).to₂)⟩)
    fun _ _ same => Subtype.ext <| funext fun a => by simpa using congr($same.1 (Encodable.encode a))

/-- An oracle machine that runs in polynomial time. Its input and its output are codes. -/
abbrev Machine : Type := {M : OracleAlgorithm Tree BitString Bool BitString // M.IsPolyTime}

instance : Countable Machine := by
  refine Injective.countable
    (f := fun M : Machine => (Subtype.mk _ M.2.rounds, Subtype.mk _ M.2.query, Subtype.mk _ M.2.output)) ?_
  rintro ⟨⟨rounds, query, output⟩, _⟩ ⟨⟨rounds', query', output'⟩, _⟩ same
  simpa [funext_iff] using same

/-! ## Decision trees -/

section
variable {Q R α β : Type} (query : List R → Q) (output : List R → β)

/-- Ask `k` more queries, given the answers so far. -/
def askMore : ℕ → List R → QueryAlg Q R β
  | 0, answers => .ret (output answers)
  | k + 1, answers => .ask (query answers) fun r => askMore k (answers ++ [r])

/-- The decision tree of an algorithm on one input. -/
def decisionTree (M : OracleAlgorithm α Q R β) (x : α) : QueryAlg Q R β := askMore (M.query x) (M.output x) (M.rounds x) []

@[simp] theorem run_decisionTree (M : OracleAlgorithm α Q R β) (x : α) (O : Q → R) :
    (decisionTree M x).run O = M.run O x := by
  have (k j : ℕ) : (askMore (M.query x) (M.output x) k (M.answers O x j)).run O = M.output x (M.answers O x (k + j)) := by
    induction k generalizing j with
    | zero => rw [Nat.zero_add]; rfl
    | succ k ih => rw [Nat.add_right_comm]; exact ih (j + 1)
  exact this _ 0

theorem costsAtMost_decisionTree {M : OracleAlgorithm α Q R β} {x : α} {cost : Q → ℕ} {m : ℕ}
    (cheap : ∀ answers, answers.length < M.rounds x → cost (M.query x answers) ≤ m) :
    (decisionTree M x).CostsAtMost cost (M.rounds x * m) := by
  have (k : ℕ) (l : List R) (h : l.length + k ≤ M.rounds x) :
      (askMore (M.query x) (M.output x) k l).CostsAtMost cost (k * m) := by
    induction k generalizing l with
    | zero => trivial
    | succ k ih =>
      have := cheap l (by omega)
      rw [Nat.succ_mul]
      exact ⟨by omega, fun r => (ih (l ++ [r]) (by simp; omega)).mono (by omega)⟩
  exact this _ [] (by simp)

end

/-- The decision tree of a machine on the input `(t, x)`, whose output is read as an element of `Y`. -/
def Machine.tree {X : Type} [Coded X] (M : Machine) (Y : Type) [Coded Y] [Nonempty Y] (t : ℕ) (x : X) :
    QueryAlg BitString Bool Y := (decisionTree M.1 (enc (t, x))).map (invFun encode)

variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)] [∀ t, Nonempty (Y t)]

theorem EfficientWith.exists_tree {O : Oracle} {f : ∀ t, X t → Y t} (h : EfficientWith O f) :
    ∃ M : Machine, ∀ t x, (M.tree (Y t) t x).run O = f t x := by
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := ext enc X) (f := fun x => encode (f x.1 x.2)) (PolyTimeWith.oTime h)
  refine ⟨⟨M, hM⟩, fun t x => ?_⟩
  rw [Machine.tree, QueryAlg.run_map, run_decisionTree]
  exact (congrArg _ (run ⟨t, x⟩)).trans (leftInverse_invFun encode_injective _)

variable (Y) in
/-- On inputs of polynomial length, the number of queries and their total length are polynomial. -/
theorem Machine.exists_cost (M : Machine) (short : Bounded enc X) :
    ∃ q, PolyBounded q ∧ ∀ t (x : X t), (M.tree (Y t) t x).CostsAtMost (·.length + 1) (q t) := by
  obtain ⟨k, length⟩ := M.2.short
  obtain ⟨q, hq, le⟩ := ((M.2.rounds.ptime.pbound.mul ((PBound.size.add (.const 1)).pow k)).pull
    (e' := ext enc X) (ext enc X) .self).exists_forall_le short
  refine ⟨q, polyBounded_of_pbound hq, fun t x => ((costsAtMost_decisionTree fun l few => ?_).mono (le ⟨t, x⟩)).map _⟩
  have bound := length (enc (t, x)) l few
  rw [codeLength_eq, codeLength_eq] at bound
  exact (length_lt_size_enc _).trans_le bound

end WhiteBox
