import OneWayActions.OneOracle.Encodings

/-!
# A vote computes on encodings

The oracle only encodes and holds votes. But if the hash of the result of an operation can usually be found from the hashes
of its arguments, then a vote elects that result. The paper adds two encodings in this way (Corollary 7.4). We do the same
for the action and for the transporter algorithm, which in the paper have queries of their own.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter Hashing

/-- A candidate with three quarters of the votes is the only one to pass a threshold between 1/3 and 2/3. -/
theorem Hashing.Ballot.winners_eq {H : Hashing} {w : H.Ballot} (three : w.precision = 3) {p : H.Decoded} {c : H.Candidate}
    (short : ∀ z, c = .inr z → H.length z ≤ w.size) (popular : 3 / 4 ≤ w.share p c) (τ : List Bool) :
    w.winners p τ = {c} := by
  have low := w.le_threshold τ
  have high := w.threshold_lt τ
  rw [three, Nat.cast_ofNat] at low high
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨(w.mem_winners _ _).2 ⟨short, by linarith⟩, fun c' mem => ?_⟩
  by_contra ne
  have both := (Law.le_pr_and _ _ _).trans (w.pr_both_le p ne)
  rw [three, Nat.cast_ofNat, ← share_eq, ← share_eq] at both
  linarith [((w.mem_winners _ _).1 mem).2]

/-- An operation on two positions, either of which may be missing, whose result is a plain value or a position. Its first
argument is a hash function. With the identity it is the true operation, and otherwise it is meant to work on hashes. -/
abbrev Operation (Ω β : Type) : Type := (Ω → Ω) → Option Ω → Option Ω → β ⊕ Ω

/-- The operation *passes to the quotient:* from hashed arguments, it usually finds the hash of the true result. -/
def RandomHash.Passes {Ω β : Type} (h : RandomHash Ω) (Φ : Operation Ω β) : Prop :=
  ∀ p p', 3 / 4 ≤ h.keys.pr fun ω => Φ (h.rep ω) (p.map (h.rep ω)) (p'.map (h.rep ω)) = (Φ id p p').map id (h.rep ω)

/-- It passes to the quotients of all levels. -/
def Tower.Passes {Ω β : Type} (T : Tower Ω) (Φ : Operation Ω β) : Prop :=
  ∀ j, 0 < j → j ≤ T.height → (T.level j).Passes Φ

theorem RandomHash.passes_of_forall {Ω β : Type} {h : RandomHash Ω} {Φ : Operation Ω β}
    (always : ∀ ω p p', Φ (h.rep ω) (p.map (h.rep ω)) (p'.map (h.rep ω)) = (Φ id p p').map id (h.rep ω)) : h.Passes Φ :=
  fun p p' => by rw [Law.pr_eq_one _ fun ω => always ω p p']; norm_num

theorem bounded_str {α : Type} {e : α → Tree} {n : α → ℕ} (h : PTime e n) : Bounded e fun a => Str (n a) := by ptime

/-! ## How one voter performs an operation -/

namespace Operation
variable {Ω : ℕ → Type} {n : ℕ} {β : Type} [Finite β]

/-- The plain values are numbered, so that one can vote for them. -/
def number (b : β) : ℕ := Finite.equivFin β b

theorem number_injective : (number : β → ℕ).Injective := Fin.val_injective.comp (Finite.equivFin β).injective

/-- The oracle has positions of all parameters. This picks out those of the parameter `n`. -/
def atParameter (n : ℕ) : (Σ n, Ω n) → Option (Ω n) := Function.partialInv (Sigma.mk n)

theorem atParameter_mk (z : Ω n) : atParameter n ⟨n, z⟩ = some z := Function.partialInv_left sigma_mk_injective z

/-- The vote of one who has the hash function `π` and is shown the hashes `a` and `a'`. -/
def vote (Φ : Operation (Ω n) β) (π : Ω n → Σ n, Ω n) (a a' : Option (Σ n, Ω n)) : ℕ ⊕ Σ n, Ω n :=
  (Φ (fun z => (atParameter n (π z)).getD z) (a.bind (atParameter n)) (a'.bind (atParameter n))).map number (Sigma.mk n)

theorem vote_mk (Φ : Operation (Ω n) β) (r : Ω n → Ω n) (p p' : Option (Ω n)) :
    Φ.vote (fun z => ⟨n, r z⟩) (p.map fun z => ⟨n, r z⟩) (p'.map fun z => ⟨n, r z⟩) =
      (Φ r (p.map r) (p'.map r)).map number (Sigma.mk n) := by
  cases p <;> cases p' <;> simp [vote, atParameter_mk]

end Operation

/-! ## The result is elected -/

namespace Towers
variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω) {n : ℕ} {β : Type} {Φ : Operation (Ω n) β}

/-- A query of any size uses a level of the tower, or else sees the positions themselves. -/
theorem passes_hashAt (passes : (T.tower n).Passes Φ) (s : ℕ) : (T.hashAt s n).Passes Φ := by
  rw [hashAt]
  split_ifs with low
  · exact passes _ (lt_of_lt_of_le (by decide) (le_levelOfSize s)) low
  · refine RandomHash.passes_of_forall fun ω p p' => ?_
    simp [show (RandomHash.identity (Ω n)).rep ω = id from funext ((RandomHash.identity _).hash_rep ω)]

variable [Finite β] (y y' : Str (T.length n))

variable (Φ) in
/-- The voting query that applies `Φ` to the encodings `y` and `y'`. -/
def ballotFor : T.hashing.Ballot where
  inputs := {listOfStr y, listOfStr y'}
  program π a := .pure (Φ.vote (fun z => π ⟨n, z⟩) (a (listOfStr y)) (a (listOfStr y')))
  precision := 3
  precision_pos := by decide
  padding := 2 * T.length n + 5

theorem size_ballotFor : (T.ballotFor Φ y y').size = 2 * T.length n + 5 :=
  max_eq_left (by by_cases same : listOfStr y = listOfStr y' <;> simp [ballotFor, same] <;> omega)

/-- The true result gets three quarters of the votes. -/
theorem le_share_ballotFor (passes : (T.tower n).Passes Φ) (w : T.hashing.World) :
    3 / 4 ≤ (T.ballotFor Φ y y').share ((T.ballotFor Φ y y').positions w.table)
      ((Φ id (T.decode w n y) (T.decode w n y')).map Operation.number (Sigma.mk n)) :=
  calc _ ≤ _ := T.passes_hashAt passes (T.ballotFor Φ y y').size (T.decode w n y) (T.decode w n y')
    _ ≤ ((T.hashing.voters (T.ballotFor Φ y y').size).map fun π (z : Ω n) => π ⟨n, z⟩).pr fun π =>
        Φ.vote π ((T.decode w n y).map π) ((T.decode w n y').map π) =
          (Φ id (T.decode w n y) (T.decode w n y')).map Operation.number π := by
      rw [T.voters_map (by rw [size_ballotFor]; omega), Law.pr_map]
      refine Law.pr_mono _ fun ω right => ?_
      rw [Operation.vote_mk, right, Sum.map_map]
      rfl
    _ = _ := by simp [Ballot.share, Ballot.positions, ballotFor, decode_listOfStr, Law.pr_eq, Function.comp_def]

/-- So the oracle reports it, and nothing else. -/
theorem elected_ballotFor (passes : (T.tower n).Passes Φ) (w : T.hashing.World) :
    (oracle w.table (.vote (T.ballotFor Φ y y'))).elected =
      {((Φ id (T.decode w n y) (T.decode w n y')).map id (T.encode w n)).map Operation.number listOfStr} := by
  have popular := T.le_share_ballotFor y y' passes w
  generalize Φ id (T.decode w n y) (T.decode w n y') = result at popular
  have short (z) (eq : result.map Operation.number (Sigma.mk n) = .inr z) : T.length z.1 ≤ (T.ballotFor Φ y y').size := by
    cases result <;> cases eq
    exact le_of_le_of_eq (show T.length n ≤ _ by omega) (T.size_ballotFor y y').symm
  simp only [oracle]
  rw [Ballot.winners_eq rfl short popular, Finset.image_singleton]
  cases result <;> simp [listOfStr_encode]

/-- **One vote performs any operation that passes to the quotients.** -/
theorem exists_vote (passes : (T.tower n).Passes Φ) :
    ∃ alg : T.hashing.Alg (β ⊕ Str (T.length n)), alg.CostsAtMost Query.size (2 * T.length n + 5) ∧
      ∀ w : T.hashing.World, alg.run (oracle w.table) = (Φ id (T.decode w n y) (T.decode w n y')).map id (T.encode w n) := by
  let query : T.hashing.Query := .vote (T.ballotFor Φ y y')
  let report (r : β ⊕ Str (T.length n)) : Finset (ℕ ⊕ List Bool) := {r.map Operation.number listOfStr}
  have size : query.size ≤ 2 * T.length n + 5 := (T.size_ballotFor y y').le
  have readable : report.Injective := Finset.singleton_injective.comp
    (Operation.number_injective.sumMap (Function.LeftInverse.injective strOfList_listOfStr))
  exact ⟨(QueryAlg.query query).map fun a : Answer => report.invFun a.elected, .map (QueryAlg.costsAtMost_query.2 size) _,
    fun w => (congrArg report.invFun (T.elected_ballotFor y y' passes w)).trans (Function.leftInverse_invFun readable _)⟩

/-- In almost all worlds, a machine can perform such an operation on encodings, and process the result in any fixed way. -/
theorem eventually_operates {α : Type} [Coded α] {β Y : α → Type} [∀ a, Finite (β a)] [∀ a, Coded (Y a)] {n : α → ℕ}
    (computed : PTime enc n) (short : Bounded enc Y) {Φ : ∀ a, Operation (Ω (n a)) (β a)}
    (passes : ∀ a, (T.tower (n a)).Passes (Φ a)) (y y' : ∀ a, Str (T.length (n a)))
    (finish : ∀ a, β a ⊕ Str (T.length (n a)) → Y a) :
    ∀ᶠ w in T.hashing.worlds, w.oracle.Computes fun a =>
      finish a ((Φ a id (T.decode w _ (y a)) (T.decode w _ (y' a))).map id (T.encode w _)) := by
  choose alg cheap correct using fun a => T.exists_vote (y a) (y' a) (passes a)
  simpa only [QueryAlg.run_map, correct] using eventually_computes (fun a => (alg a).map (finish a))
    (budget := fun a => 2 * T.length (n a) + 5) (by ptime) (fun a => (cheap a).map _) short

end Towers
end OneWayActions
