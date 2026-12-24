import EKEX.Sessions.Existence
import EKEX.Definitions.Attackers

/-! # A protocol that gives its key away

Bob simply sends his 256 bits. The protocol has an admissible implementation, and anyone who hashes these bits can tell the
key from a random string. -/

noncomputable section
namespace EKEX.Leaky
open Complexity

def batchOf (x : Fin 256 → Bool) : Batch (Fin 256 → Bool) 256 := ⟨x, fun _ => true, x, x⟩

@[reducible] def protocol : Protocol where
  Messages := Fin 256 → Bool
  runs := 256
  fewest := 0
  most := 256
  batch := law batchOf

open Classical in
@[reducible] def implementation : Implementation protocol where
  length := 256
  encode x := x
  play c := (fun l => .completed (batchOf (eightStrings c.1 l)), eightStrings c.2)
  first B strings := if B.aliceString ∈ strings then B.aliceString else Classical.epsilon (· ∈ strings)
  first_mem B strings h := by split_ifs with own; exacts [own, Classical.epsilon_spec h]

theorem admissible : implementation.Admissible := by
  refine ⟨by norm_num, IsProj.id.hasCirc,
    law fun x : Fin 8 → Fin 256 → Bool => (fun l => .completed (batchOf (x l)), fun l => batchOf (x l)), ?_, ?_, ?_, ?_⟩
  · refine .of_eq ?_ (by positivity)
    refine (law_pair (fun c l => Outcome.completed (P := protocol) (length := 256) (batchOf (eightStrings c l))) eightStrings).trans ?_
    rw [law_eightStrings, law_map]
    exact congrArg (Law.prod · _) (law_comp law_eightStrings fun (x : Fin 8 → Fin 256 → Bool) (l : Fin 8) =>
      Outcome.completed (P := protocol) (length := 256) (batchOf (x l)))
  · exact (law_map _ _).trans (law_pi_eq_pi fun _ : Fin 8 => batchOf)
  · intro x hx l B h
    obtain ⟨_, rfl⟩ := mem_support_law.1 hx
    exact Outcome.completed.inj h
  · rw [pr_law, Law.pr_eq_zero _ fun _ ⟨_, _, h⟩ => by cases h]
    positivity

theorem session_shows (H : Hash) (seeds : Seed × Seed) : ∃ (x : Fin 256 → Bool) (salt : Salt) (tags : Tag × Option Tag),
    (implementation.session H seeds).transcript 0 = some (x, some (salt, tags)) ∧
      (implementation.session H seeds).bobKey = some (H (keyInput 0 salt x)).key := by
  have first (x : Fin 8 → Fin 256 → Bool) (salt : Fin 8 → Salt) (later : List (Fin 8)) :
      implementation.derive H (fun l => .completed (batchOf (x l))) salt (0 :: later) =
        let y := H (keyInput 0 (salt 0) (x 0))
        ⟨[(x 0, some (salt 0, y.tag, some y.conf))], some y.key, some y.key⟩ := by
    have alice : (batchOf (x 0)).aliceString = x 0 := funext fun _ => Bool.true_and _
    have bob : (batchOf (x 0)).bobString = x 0 := alice
    have count : ¬256 < (batchOf (x 0)).keptCount := not_lt.2 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    have own : x 0 ∈ {s | (batchOf (x 0)).Tries s ∧ (H (keyInput 0 (salt 0) s)).tag = (H (keyInput 0 (salt 0) (x 0))).tag} :=
      ⟨⟨fun _ _ => rfl, by rw [alice, hammingDist_self]; omega⟩, rfl⟩
    have sent : (batchOf (x 0)).messages = x 0 := rfl
    classical
    rw [Implementation.derive]
    simp only [sent, alice, bob, count, Nat.not_lt_zero, or_self, ite_false, ite_eq_left own, ite_eq_left (Set.nonempty_of_mem own), ite_true]
  unfold Implementation.session
  simp only [List.finRange_succ (n := 7), first]
  exact ⟨_, _, _, rfl, rfl⟩

/-- To hash the bits that were sent, and compare one bit of the result with the answer to a Test. -/
def Compares (eve : Strategy (Fin 1 → implementation.Transcript) 1) : Prop :=
  ∀ H (t : Fin 1 → implementation.Transcript) (keys : Keys 1) (x : Fin 256 → Bool) salt tags key,
    t 0 0 = some (x, some (salt, tags)) → keys 0 true = some key →
      eve H t keys = if xor (key 0) ((H (keyInput 0 salt x)).key 0) then 1 else 0

theorem Compares.advantage {eve : Strategy (Fin 1 → implementation.Transcript) 1} (h : Compares eve) :
    implementation.advantage eve = 1 / 2 := by
  have value (real : Bool) : implementation.game eve real = if real then 0 else 1 / 2 := by
    refine (Law.ex_congr _ fun H => (Law.ex_congr _ fun seeds => ?_).trans (Law.ex_const _ _)).trans (Law.ex_const _ _)
    obtain ⟨x, salt, tags, shown, key⟩ := session_shows H (seeds 0)
    rw [Law.ex_congr _ fun random : Fin 1 → Key => h H _ _ x salt tags (if real then (H (keyInput 0 salt x)).key else random 0) shown
      (by rw [key]; cases real <;> rfl)]
    generalize (H (keyInput 0 salt x)).key = k
    cases real
    · simp only [Bool.false_eq_true, ite_false]
      rw [← Law.pr_eq, pr_unif_apply (0 : Fin 1) fun r : Key => xor (r 0) (k 0) = true,
        pr_unif_apply (0 : Fin 512) fun b => xor b (k 0) = true, Law.pr_eq, ex_unif_bool]
      cases k 0 <;> norm_num
    · simp
  rw [Implementation.advantage, value, value]
  norm_num

/-- Wires for one query and one request. -/
abbrev Wire : Type := (Fin 1088 ⊕ Fin 1088) ⊕ Fin 2 ⊕ Option (Fin 512)

/-- The input of the query can be read off the transcript, and so can a 1 for the request. -/
theorem exists_input : ∃ input : Wire → Option (Idx (Fin 1 → implementation.Transcript)),
    ∀ (t : Fin 1 → implementation.Transcript) (x : Fin 256 → Bool) salt tags, t 0 0 = some (x, some (salt, tags)) → ∀ w,
      (input w).elim false (wiresOf t) =
        Sum.elim (Sum.elim (keyInput 0 salt x) fun _ => false) (Sum.elim (fun _ => true) fun _ => false) w := by
  let ofSalt (i : Fin 256) : Option (Idx (Fin 1 → implementation.Transcript)) := some ⟨0, 0, .inr (.inr (.inr (.inl ⟨i, ()⟩)))⟩
  let ofString (i : Fin 828) : Option (Idx (Fin 1 → implementation.Transcript)) :=
    if h : i.val < 256 then some ⟨0, 0, .inr (.inl ⟨⟨i, h⟩, ()⟩)⟩ else none
  refine ⟨Sum.elim (Sum.elim (Fin.append (Fin.append (fun _ : Fin 4 => none) ofSalt) ofString) fun _ => none)
    (Sum.elim (fun _ => some ⟨0, 0, .inl ()⟩) fun _ => none), fun t x salt tags shown => ?_⟩
  have read (i : Idx (Option implementation.Record)) :
      wiresOf t (⟨0, 0, i⟩ : Σ _ : Fin 1, Σ _ : Fin 8, Idx (Option implementation.Record)) =
        wiresOf (α := Option implementation.Record) (some (x, some (salt, tags))) i :=
    congrArg (wiresOf · i) shown
  have append {m n : ℕ} {u : Fin m → _} {v : Fin n → _} {u' : Fin m → Bool} {v' : Fin n → Bool}
      (hu : ∀ i, Option.elim (u i) false (wiresOf t) = u' i) (hv : ∀ i, Option.elim (v i) false (wiresOf t) = v' i) :
      ∀ i, (Fin.append u v i).elim false (wiresOf t) = Fin.append u' v' i :=
    Fin.addCases (fun i => by rw [Fin.append_left, Fin.append_left, hu]) fun i => by rw [Fin.append_right, Fin.append_right, hv]
  have number (i : Fin 4) : Option.elim none false (wiresOf t) =
      ![false, (0 : Fin 8).val.testBit 0, (0 : Fin 8).val.testBit 1, (0 : Fin 8).val.testBit 2] i := by fin_cases i <;> simp
  have salted (i : Fin 256) : (ofSalt i).elim false (wiresOf t) = salt i :=
    (read (.inr (.inr (.inr (.inl ⟨i, ()⟩))))).trans (F2.toBool_ofBool (salt i))
  have string (i : Fin 828) : (ofString i).elim false (wiresOf t) = if h : i.val < 256 then x ⟨i, h⟩ else false := by
    simp only [ofString]
    split_ifs with h
    exacts [(read (.inr (.inl ⟨⟨i, h⟩, ()⟩))).trans (F2.toBool_ofBool (x ⟨i, h⟩)), rfl]
  have all := append (u := Fin.append (fun _ : Fin 4 => none) ofSalt) (v := ofString)
    (append (u := fun _ => none) (v := ofSalt) number salted) string
  rintro ((i | _) | _ | _)
  · rw [Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl]
    unfold keyInput
    exact all i
  · rfl
  · exact read (.inl ())
  · rfl

end EKEX.Leaky
