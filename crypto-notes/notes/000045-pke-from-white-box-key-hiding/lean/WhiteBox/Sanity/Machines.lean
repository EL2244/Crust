import Shared.Complexity.Machines.StackEquivalence
import Shared.Probability.PMF
import WhiteBox.Background.Settings
import WhiteBox.Sanity.StrongOracles
import WhiteBox.Separation.Machines
import WhiteBox.Separation.PublicKeys.Circuit
import WhiteBox.Statements.Sanity

/-!
# Oracle machines can do what they should

The first two imports bring in the shared library's comparisons with Mathlib, so that they are checked with this project.
-/

namespace WhiteBox
open Complexity Cryptography Separation

theorem oracle_machines_extend_machines : OracleMachinesExtendMachines := fun X Y _ _ => by
  refine ⟨fun f => efficientWith_iff.trans (Time.plain_iff.trans efficient_iff.symm), fun ⟨c, short⟩ A => ?_⟩
  have bounded : Bounded enc X :=
    ⟨fun t => t ^ c + c, PTime.pbound (by ptime), fun t x => (codeLength_eq x).ge.trans (short t x)⟩
  exact (pptWith_iff bounded).trans (Sample.plain_iff.trans ppt_iff.symm)

/-- If `A` can be computed from `O` and `B`, then it adds nothing to them. -/
theorem Oracle.reducesTo_join {O A B : Oracle} (runs : A.ReducesTo (O.join B)) : (O.join A).ReducesTo (O.join B) := by
  have left : Time enc (fun z : BitString => O z.tail) (.of (O.join B)) :=
    (Time.ask O (by ptime)).mono Power.le_join_left
  have right : Time enc (fun z : BitString => A z.tail) (.of (O.join B)) :=
    (Time.of_iff.2 runs).pull List.tail (show PTime enc fun z : BitString => z.tail by ptime)
  refine Time.of_iff.1 ((Time.name _
    (fun z (b : Bool × Bool) => if z = [] then false else if z.headD false then b.1 else b.2)
    (right.pair left) (.of_ptime (by ptime))).congr ?_)
  rintro (_ | ⟨_ | _, _⟩) <;> rfl

theorem reductions_can_run_adversaries : ReductionsCanRunAdversaries :=
  fun _ _ _ runs _ _ _ _ _ ⟨coins, f, few, efficient, laws⟩ => ⟨coins, f, few, efficientWith_iff.2
    ((efficientWith_iff.1 efficient).mono (Power.of_le_of (Oracle.reducesTo_join (PolyTimeWith.oTime runs)))), laws⟩

/-- The case of one algorithm. The oracle lists its number of questions, its next question and its output. -/
theorem exists_oracle_for_time (M : OracleAlgorithm BitString BitString Bool BitString) (c : ℕ)
    (cheap : ∀ x answers, answers.length ≤ M.rounds x →
      M.rounds x + (M.query x answers).length + (M.output x answers).length ≤ (x.length + 1) ^ c) :
    ∃ B : Oracle, ∀ O : Oracle, Time enc (M.run O) (.of (O.join B)) := by
  let table : Answers := fun | .f x => .replicate (M.rounds x) true | .obf x l => M.query x l | .eval x l => M.output x l
  refine ⟨bitOracle table, fun O => ?_⟩
  let n (x : BitString) : ℕ := (x.length + 1) ^ c
  have hn : PTime enc n := by simp only [n]; ptime
  have few (x : BitString) : M.rounds x ≤ n x := le_trans (by omega) (cheap x [] (Nat.zero_le _))
  have length (x : BitString) (k : ℕ) : (M.answers O x k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [OracleAlgorithm.answers, ih]
  let E := ext (ext (enc : BitString → Tree) fun _ => ℕ) fun _ => List Bool
  have bound : PTime E fun x => n x.1.1 := hn.pull _ PTree.self.fst.fst
  have rounds : Time E (fun x => (table (.f x.1.1)).take (n x.1.1)) (.of (O.join (bitOracle table))) :=
    (time_readAnswer table (fun x : Σ _ : Σ _ : BitString, ℕ, List Bool => .f x.1.1) _ (hn := bound)).mono
      Power.le_join_right
  have query : Time E (fun x => (table (.obf x.1.1 x.2)).take (n x.1.1)) (.of (O.join (bitOracle table))) :=
    (time_readAnswer table (fun x : Σ _ : Σ _ : BitString, ℕ, List Bool => .obf x.1.1 x.2) _ (hn := bound)).mono
      Power.le_join_right
  have answer : Time E (fun x => O ((table (.obf x.1.1 x.2)).take (n x.1.1))) (.of (O.join (bitOracle table))) :=
    .name _ (fun _ (z : BitString) => O z) query ((Time.ask O PTime.var).mono Power.le_join_left)
  have step : Time E (fun x => if x.1.2 < ((table (.f x.1.1)).take (n x.1.1)).length then
      x.2 ++ [O ((table (.obf x.1.1 x.2)).take (n x.1.1))] else x.2) (.of (O.join (bitOracle table))) :=
    .name _ (fun x (y : BitString × Bool) => if x.1.2 < y.1.length then x.2 ++ [y.2] else x.2) (rounds.pair answer)
      (.of_ptime (by ptime))
  obtain ⟨b, hb, small⟩ := (Bounded.const (e := (enc : BitString → Tree)) Bool).list hn.pbound
  have answers : Time enc (fun x => M.answers O x (min (n x) (M.rounds x))) (.of (O.join (bitOracle table))) := by
    refine Time.of_iff.2 (OTime.recurrence_of_small (σ := fun x i => M.answers O x (min i (M.rounds x)))
      (fun x i l => if i < ((table (.f x)).take (n x)).length then l ++ [O ((table (.obf x l)).take (n x))] else l)
      (fun x i _ => ?_) hn (PTime.nil.congr fun _ => rfl) (Time.of_iff.1 step) hb
      fun x i hi => small x ⟨_, (length ..).trans_le ((min_le_left ..).trans hi)⟩)
    have count : ((table (.f x)).take (n x)).length = M.rounds x := by simp [table, few x]
    rw [count]
    split_ifs with more
    · have short := cheap x (M.answers O x i) ((length x i).trans_le more.le)
      rw [min_eq_left more, min_eq_left more.le, List.take_of_length_le (le_trans (by simp only [table]; omega) short)]
      rfl
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
  refine (Time.name _ (fun x (l : List Bool) => (table (.eval x l)).take (n x)) answers
    ((time_readAnswer table (fun x : Σ _ : BitString, List Bool => .eval x.1 x.2) fun x => n x.1).mono
      Power.le_join_right)).congr fun x => ?_
  have short := cheap x (M.answers O x (M.rounds x)) (length ..).le
  rw [min_eq_right (few x), List.take_of_length_le (le_trans (by simp only [table]; omega) short)]
  rfl

theorem unlimited_time_is_an_oracle : UnlimitedTimeIsAnOracle := fun M cheap => by
  choose c cheap using cheap
  choose B runs using fun i => exists_oracle_for_time (M i) (c i) (cheap i)
  obtain ⟨X, above⟩ := Oracle.exists_reducesTo B
  refine ⟨X, fun O i => OTime.polyTimeWith (Time.of_iff.1 ((runs i O).mono (Power.of_le_of (Oracle.reducesTo_join ?_))))⟩
  exact Time.of_iff.1 ((Time.of_iff.2 (above i)).mono Power.le_join_right)

theorem machines_can_use_the_oracle : MachinesCanUseTheOracle := fun Γ => by
  have short (q : Query BitString) : (Γ.ask q).length ≤ 4 * codeLength q := by
    grw [← q.size_le_codeLength]
    rcases q with x | ⟨C, r⟩ | ⟨h, x⟩ <;> rw [Query.size]
    exacts [(Γ.length_f x).trans_le (by omega), (Γ.length_obf C r).trans_le (by omega), (Γ.length_eval h x).trans (by omega)]
  exact efficientWith_iff.2 <|
    (time_readAnswer Γ.ask (fun x : Σ _ : ℕ, Query BitString => x.2) fun x => 4 * codeLength x.2).congr
      fun x => (List.take_of_length_le (short x.2)).symm

/-- Unlike `pptWith_iff`, this needs no bound on the length of the input. -/
theorem PPTWith.sample {X Y : Type} [Coded X] [Coded Y] {O : Oracle} {A : ℕ → X → Law Y} (h : PPTWith O A) :
    Sample (ext enc fun _ : ℕ => X) (fun x => A x.1 x.2) (.of O) := by
  obtain ⟨r, g, hr, hg, same⟩ := h
  replace hr := hr.ptime
  rw [efficientWith_iff] at hg
  simp only [same]
  relative

theorem machines_are_query_adversaries : MachinesAreQueryAdversaries := fun O => by
  refine ⟨fun A h => exists_queryAdversary A h.sample, fun A h => ?_, fun A h => exists_queryAdversary A h.sample⟩
  have circuits := Lockbox.recognized_circuit (e := (enc : Unit → Tree))
  have choice : Sample enc (fun t : ℕ => A t ()) (.of O) := h.sample.pull (fun t => ⟨t, ()⟩) (PTree.self.node (.const _))
  exact (choice.exists_queryAdversary (circuits.prod (circuits.prod (by ptime)))).imp fun _ => congrFun

end WhiteBox
