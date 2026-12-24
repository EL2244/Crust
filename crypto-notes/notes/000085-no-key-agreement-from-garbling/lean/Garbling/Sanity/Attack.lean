import Garbling.Common.RandomTable
import Garbling.Separation.Strings

/-!
# Breaking a protocol means what it should

The integrals in the definition exist, an eavesdropper who meets it finds the key, and it can fail.
-/

noncomputable section
namespace Garbling.Sanity
open Cryptography MeasureTheory Classical

variable {A B M K : Type} {mode : Mode} {F : Format} {P : OracleProtocol Query Answer A B M K} {E : Eavesdropper M K}

/-- If the protocol and Eve have bounded cost, then both functions in the definition of `BreaksWithLoss` are integrable.
So their integrals are the probabilities of the event, and not Lean's default value. -/
theorem integrals_exist {n c : ℕ} (cost : ProtocolCost P Query.length n) (cheap : EveCost E c)
    (event : List M × K × K → Prop) :
    Integrable (fun H => (execution P (oracle F H)).pr event) (randomTable mode) ∧
      Integrable (fun H => (eavesdropping F P E H).pr event) (randomTable mode) :=
  have finite {X : Table → Law _} (h : DependsOn X (queriesUpTo (n + c))) :
      Integrable (fun H => (X H).pr event) (randomTable mode) :=
    .of_mem_Icc 0 1 (measurable_of_dependsOn fun _ _ same => congrArg (Law.pr · event) (h same)).aemeasurable
      (.of_forall fun _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩)
  ⟨finite (execution_dependsOn cost le_self_add), finite (eavesdropping_dependsOn cost cheap le_self_add le_add_self)⟩

/-- An eavesdropper who breaks a protocol with loss `δ` finds Bob's key as often as Alice does, up to `δ`. -/
theorem breaking_finds_the_key {δ : ℝ} (h : BreaksWithLoss mode F P E δ) :
    (∫ H, (execution P (oracle F H)).pr (fun (_, kA, kB) => kA = kB) ∂randomTable mode) - δ ≤
      ∫ H, (eavesdropping F P E H).pr (fun (_, kE, kB) => kE = kB) ∂randomTable mode :=
  sub_le_of_abs_sub_le_right (h _)

/-- No message is sent, and both parties take the hash of one bit as their key. -/
def sharedHash : OracleProtocol Query Answer Unit Unit Unit Answer where
  secretA := .pure ()
  secretB := .pure ()
  messages := 0
  sayA _ _ := .ret ()
  sayB _ _ := .ret ()
  keyA _ _ := .query (.hash [true])
  keyB _ _ := .query (.hash [true])

theorem sharedHash_cost : ProtocolCost sharedHash Query.length 8 := fun _ _ _ _ _ => by
  simp [sharedHash, OracleProtocol.askedA, OracleProtocol.askedB, Query.length]

theorem pr_guess_le_half (k : Answer) : (entry mode (.hash [true])).pr (k = ·) ≤ 1 / 2 := by
  have uniform : entry mode (.hash [true]) = law (Answer.word (n := 1)) := by cases mode <;> rfl
  rw [uniform, pr_law, ← pow_one (2 : ℝ)]
  exact Separation.pr_word_le le_rfl fun _ _ a b => Separation.word_inj.1 (a.symm.trans b)

/-- An eavesdropper who cannot afford a query does not break this protocol. -/
theorem queries_are_needed (mode : Mode) (F : Format) : ¬AllProtocolsBroken mode F fun _ => 3 := by
  intro all
  obtain ⟨E, cheap : EveCost E 3, breaks⟩ := all _ _ _ _ sharedHash 8 (by decide) sharedHash_cost (Nat.zero_le _)
  have silent (alg) (mem : alg ∈ (E []).support) : ∃ k, alg = .ret k := by
    have cost := cheap [] alg mem
    rcases alg with k | ⟨q | ⟨e, _⟩, _⟩
    · exact ⟨k, rfl⟩
    · exact absurd (q.four_le_length.trans cost.1) (by decide)
    · exact absurd ((Query.eval e).four_le_length.trans ((Nat.le_add_right _ _).trans cost.1)) (by decide)
  -- Alice always has Bob's key, and Eve has it at most half of the time.
  let table := tableOn mode (queriesUpTo 8)
  have alice : (table.bind fun H => execution sharedHash (oracle F H)).pr (fun o => o.2.1 = o.2.2) = 1 :=
    (table.ex_congr fun _ => ite_eq_left rfl).trans (table.ex_const 1)
  have eve : (table.bind (eavesdropping F sharedHash E)).pr (fun o => o.2.1 = o.2.2) ≤ 1 / 2 := by
    refine (table.ex_comm (E []) fun H alg =>
      if alg.run (eveOracle F H) = oracle F H (.hash [true]) then 1 else 0).trans_le ?_
    refine Law.ex_le_const_support _ fun alg mem => ?_
    obtain ⟨k, rfl⟩ := silent alg mem
    simp only [oracle_hash]
    exact (ex_tableOn_apply (by simp [Query.length]) fun r => if k = r then 1 else 0).trans_le (pr_guess_le_half k)
  have close := ((breaksWithLoss_iff sharedHash_cost cheap le_rfl (by decide)).1 breaks).pr_le fun o => o.2.1 = o.2.2
  push_cast at close
  linarith

end Garbling.Sanity
