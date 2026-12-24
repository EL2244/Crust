import NoQuantumKEM.Reading.Betting

/-!
# Alice's table and Eve's table

Step 1 of the proof of Theorem 12.1. Given both keys, there is a short table `σ` outside which the oracle looks uniform.
It stands for the list of queries that a classical Alice would have made. Eve knows only the public key. She reads the
points that are likely to lie in `σ`, and records them in a table `ρ`.

Each of her queries can expose a new bias, and then `σ` has to grow. But the same `S` bits pay for all this growth. Each
of her queries also finds a point of `σ` with probability `η`, so the size of `σ` bounds the number of her queries.
-/

noncomputable section
namespace NoQuantumKEM
open Finset
open Cryptography (QueryAlg)

/-- The decision trees that produce the two tables, for public keys in `P` and secret keys in `K`. -/
structure TwoTrees (X Y P K : Register) where
  /-- The tree whose leaf is `ρ`. -/
  eve : P → DecisionTree X Y
  /-- The tree whose leaf is `ρ ∪ σ`. Nobody runs it. -/
  alice : P × K → DecisionTree X Y
  refines : ∀ z, Refines (alice z) (eve z.1)
  /-- The number of Eve's queries. -/
  queries : ℕ
  atMost : ∀ p, (eve p).AtMost queries

namespace TwoTrees
variable {X Y P K : Register} (t : TwoTrees X Y P K) (keys : (X → Y) → Law (P × K)) {η δ : ℝ} {S d : ℕ}

/-! An outcome `ω` consists of the two keys and the oracle. -/

/-- What Eve knows: the public key and `ρ`. -/
def view (ω : (P × K) × (X → Y)) : P × Table X Y := (ω.1.1, leaf (t.eve ω.1.1) ω.2)

/-- The table `ρ ∪ σ`. -/
def secretTable (ω : (P × K) × (X → Y)) : Table X Y := leaf (t.alice ω.1) ω.2

/-- The points of `σ` that Eve has not read. -/
def unread (ω : (P × K) × (X → Y)) : Finset X :=
  ((t.alice ω.1).asked ω.2).toFinset \ ((t.eve ω.1.1).asked ω.2).toFinset

/-- Eve cannot name one of them with probability above `η`. -/
def Unguessable (η : ℝ) : Prop :=
  ∀ guess : P × Table X Y → X, (joint keys).pr (fun ω => guess (t.view ω) ∈ t.unread ω) ≤ η

theorem mem_unread {ω : (P × K) × (X → Y)} {x : X} :
    x ∈ t.unread ω ↔ x ∈ (t.alice ω.1).asked ω.2 ∧ x ∉ (t.eve ω.1.1).asked ω.2 := by
  simp [unread]

/-! ## The two moves -/

/-- The expected number of unread points, plus `η` for each of Eve's queries. -/
def potential (η : ℝ) : ℝ := (joint keys).ex (fun ω => (t.unread ω).card) + t.queries * η

theorem le_potential (η : ℝ) : t.queries * η ≤ t.potential keys η :=
  le_add_of_nonneg_left (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)

/-- Add the queries of the trees `g` to `σ`. -/
def aliceReads (g : P × K → Table X Y → QueryAlg X Y ℝ) : TwoTrees X Y P K :=
  { t with alice := fun z => graft (t.alice z) (g z), refines := fun z => (refines_graft _ _).trans (t.refines z) }

theorem potential_aliceReads {g : P × K → Table X Y → QueryAlg X Y ℝ} (depth : ∀ z D, (g z D).AtMost d) (η : ℝ) :
    (t.aliceReads g).potential keys η ≤ t.potential keys η + d := by
  have grows (ω : (P × K) × (X → Y)) : (((t.aliceReads g).unread ω).card : ℝ) ≤ (t.unread ω).card + d := by
    have new : (t.aliceReads g).unread ω ⊆ t.unread ω ∪ ((g ω.1 (t.secretTable ω)).asked ω.2).toFinset := fun x => by
      simp only [mem_union, mem_unread, aliceReads, secretTable, asked_graft, List.mem_append, List.mem_toFinset]
      tauto
    exact_mod_cast (card_le_card new).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((depth _ _).card_le _) _))
  have total := (joint keys).ex_mono grows
  rw [Law.ex_add, Law.ex_const] at total
  rw [potential, potential, show (t.aliceReads g).queries = t.queries from rfl]
  linarith

/-- Eve reads the point that she guesses. -/
def eveReads (guess : P × Table X Y → X) : TwoTrees X Y P K where
  eve p := graft (t.eve p) fun D => QueryAlg.query (guess (p, D))
  alice z := graft (t.alice z) fun _ => graft (t.eve z.1) fun D => QueryAlg.query (guess (z.1, D))
  refines z H x asked := by rw [asked_graft]; exact List.mem_append_right _ asked
  queries := t.queries + 1
  atMost p := atMost_graft (t.atMost p) fun _ => QueryAlg.atMost_query (n := 0) _

theorem potential_eveReads (guess : P × Table X Y → X) (η : ℝ) :
    (t.eveReads guess).potential keys η =
      t.potential keys η + η - (joint keys).pr fun ω => guess (t.view ω) ∈ t.unread ω := by
  have shrinks (ω : (P × K) × (X → Y)) : (((t.eveReads guess).unread ω).card : ℝ) =
      (t.unread ω).card - if guess (t.view ω) ∈ t.unread ω then 1 else 0 := by
    have rest : (t.eveReads guess).unread ω = (t.unread ω).erase (guess (t.view ω)) := by
      ext x
      simp only [mem_erase, mem_unread, eveReads, view, asked_graft, List.mem_append, QueryAlg.asked_query,
        List.mem_singleton]
      tauto
    rw [rest]
    split_ifs with right
    · exact cast_card_erase_of_mem right
    · rw [erase_eq_of_notMem right, sub_zero]
  rw [potential, potential, Law.ex_congr _ shrinks, Law.ex_sub, Law.pr_eq,
    show (t.eveReads guess).queries = t.queries + 1 from rfl, Nat.cast_add_one]
  ring

/-! ## The moves come to an end -/

/-- Eve reads likely points until there are none. This does not raise the potential. -/
theorem exists_unguessable (hη : 0 < η) :
    ∃ t' : TwoTrees X Y P K, t'.potential keys η ≤ t.potential keys η ∧ (∀ z, Refines (t'.alice z) (t.alice z)) ∧
      t'.Unguessable keys η := by
  by_contra never
  have after (m : ℕ) : ∃ t' : TwoTrees X Y P K, t'.potential keys η ≤ t.potential keys η ∧
      (∀ z, Refines (t'.alice z) (t.alice z)) ∧ m ≤ t'.queries := by
    induction m with
    | zero => exact ⟨t, le_rfl, fun _ => .refl _, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨t', lower, finer, many⟩ := ih
      obtain ⟨guess, likely⟩ := not_forall.1 fun h : t'.Unguessable keys η => never ⟨t', lower, finer, h⟩
      exact ⟨t'.eveReads guess, by rw [potential_eveReads]; linarith [not_le.1 likely],
        fun z => (refines_graft _ _).trans (finer z), Nat.succ_le_succ many⟩
  obtain ⟨m, large⟩ := exists_nat_gt (t.potential keys η / η)
  obtain ⟨t', lower, -, many⟩ := after m
  linarith [t'.le_potential keys η, (div_lt_iff₀ hη).1 (large.trans_le (Nat.cast_le.2 many))]

/-- **Step 1.** After `3 S d / (δ² η)` queries by Eve, neither move is called for. -/
theorem exists_final {keys : (X → Y) → Law (P × K)} (reveals : RevealsAtMost keys S) (hδ : 0 < δ) (hη : 0 < η) (d : ℕ) :
    ∃ t : TwoTrees X Y P K, t.queries ≤ 3 * S / δ ^ 2 * d / η ∧ t.Unguessable keys η ∧ FoolsTrees keys t.alice d δ := by
  let AfterRound (m : ℕ) (T : P × K → DecisionTree X Y) : Prop :=
    ∃ t : TwoTrees X Y P K, t.alice = T ∧ t.potential keys η ≤ m * d ∧ t.Unguessable keys η
  have finishRound (m : ℕ) (t : TwoTrees X Y P K) (low : t.potential keys η ≤ m * d) :
      ∃ T, AfterRound m T ∧ ∀ z, Refines (T z) (t.alice z) :=
    let ⟨t', lower, finer, hidden⟩ := t.exists_unguessable keys hη
    ⟨t'.alice, ⟨t', rfl, lower.trans low, hidden⟩, finer⟩
  let empty : TwoTrees X Y P K := ⟨fun _ => .ret (), fun _ => .ret (), fun _ => .refl _, 0, fun _ => by simp⟩
  obtain ⟨m, _, rounds, ⟨t, rfl, low, hidden⟩, fools⟩ := reveals.exists_foolsTrees (d := d) hδ AfterRound
    ((finishRound 0 empty (by simp [potential, unread, empty])).imp fun _ => And.left) (by
      rintro m _ g ⟨t, rfl, low, -⟩ depth
      exact finishRound (m + 1) (t.aliceReads g) (by push_cast; linarith [t.potential_aliceReads keys depth η]))
  exact ⟨t, (le_div_iff₀ hη).2 (((t.le_potential keys η).trans low).trans
    (mul_le_mul_of_nonneg_right rounds d.cast_nonneg)), hidden, fools⟩

end TwoTrees

end NoQuantumKEM
