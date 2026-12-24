import NextBlock.Plants.Facts
import Hiding.Plants.StrayFacts
import Hiding.Code.GroupProver
import Hiding.Proofs.DeriveDepth
import Hiding.Proofs.FastCore
import Hiding.Proofs.ShownRows
/-! Code that meets the premises of the planted cases, and the premises that our code cannot meet. -/
namespace ByteValidator.Witness
open PlantedCases
variable (W : Warden) (fl : W.Files) (B : Prover W.Files)
/-- W, taking the listed chains only, on no call and with an empty report. -/
def only (L : List (List Str)) : Warden := {W with run := fun _ _ _ _ bs => if bs ∈ L then some ⟨[], [], []⟩ else none}
theorem only_takes {L bs} (h : bs ∈ L) (c f r g) : (only W L).run c f r g bs ≠ none := (if_pos h).trans_ne nofun
theorem only_mem {L bs c f r g} (h : (only W L).run c f r g bs ≠ none) : bs ∈ L := by_contra fun n => h (if_neg n)
theorem only_mute (L) : Mute (only W L).1 := fun c f r g bs R h => by
  cases (if_pos (only_mem W (Option.ne_none_iff_exists'.2 ⟨R, h⟩))).symm.trans h; rfl
include fl in
theorem grab_met (l) (h : l ∈ [(true, true), (false, true), (true, false)]) : ¬ Owned (only W [bO l]) :=
  grab_loses l fl h (only_mute W _) fun _ _ => only_takes W (.head _) _ _ _ _
attribute [local irreducible] sS in
include fl in
theorem stray_met : ¬ Hides (W := only W [sS]) {B with lax := (only W [sS]).run} :=
  stray_loses (W := only W [sS]) fl (only_mute W _) fun r g => only_takes W (.head _) c0 fl r g
include fl in
theorem mute_met : ¬ Seals {B with check := fun _ _ _ => .out true, owed := fun _ _ _ _ _ _ => some ([], [default]), lax := fun _ _ _ _ _ => none} :=
  mute (c := c0) (fl := fl) (bs := []) (x := default) (fun _ => rfl) (Nat.lt_irrefl 0) (fun _ _ => rfl) fun _ _ _ => rfl
/-- An empty block adds no transaction to either chain of capped_loses. -/
theorem empty_next {o m} (h : (o, m) ∈ [(tA, 0), (tB, 1)]) : ∀ ch ∈ parse c0 (o.1 ++ [eb []]), ch.txs.length ≤ m := by
  have : (parse c0 (tA.1 ++ [eb []])).all (·.txs.length ≤ 0) ∧ (parse c0 (tB.1 ++ [eb []])).all (·.txs.length ≤ 1) := by fast_decide
  rcases h with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> intro ch q <;> simp only [Option.mem_def.1 q, Option.all_some, decide_eq_true_eq] at this
  exacts [this.1, this.2]
theorem capped_no {o m} (h : (o, m) ∈ [(tA, 0), (tB, 1)]) {f r g b} (a : (only W [o.1, o.1 ++ [eb []]]).run c0 f r g (o.1 ++ [b]) ≠ none) :
    ∀ ch ∈ parse c0 (o.1 ++ [b]), ch.txs.length ≤ m := by
  have := only_mem W a
  simp only [List.mem_cons, List.append_right_eq_self, List.cons_ne_self, List.append_cancel_left_eq, List.not_mem_nil, or_false, false_or, List.cons.injEq, and_true, reduceCtorEq] at this
  exact this ▸ empty_next h

/-! Our validators, lax and owed start with the test of the files, which fails on the empty log. Our check of a proof starts with a call. -/
theorem files_call (f : Raws) (c) : f.check c (fun _ => none) = none := by
  have : ∀ a ro d n, dig (fun _ => none) a ro d n = none := fun a ro d n => by unfold dig; cases gb (fun _ => none) a ro d <;> rfl
  unfold Raws.check; simp only [this, Option.bind_none]
theorem ours_call (cl b c f r bs) : theU.run c (Raws.of f) r (fun _ => none) bs = none ∧ (mkB cl).lax c f r (fun _ => none) bs = none ∧ (mkB cl).owed b c f r (fun _ => none) bs = none :=
  ⟨congrArg (Option.bind · _) (files_call ..), congrArg (Option.bind · _) (files_call ..), congrArg (Option.bind · _) (files_call ..)⟩
def Starts {α : Type} : Q α → Prop | .ask .. => True | .done _ => False
theorem Starts.bind {α β : Type} {f : α → Q β} : ∀ {t : Q α}, Starts t → Starts (t.bind f)
  | .ask .., _ => trivial
theorem Starts.rnd (hd s no) : ∀ i, Starts (rndQ hd s no (i + 1))
  | 0 => by show Starts (chainQ _ _ _ _ _ _ _ _ _ _); generalize (_ / 80 : ℕ) = k; cases k <;> trivial
  | i + 1 => (rnd hd s no i).bind
theorem check_calls (cl f x s b) : (mkB cl).check f x s ≠ .out b := by
  have : ∀ t : Q Bool, Starts t → t.pg ≠ .out b := fun | .ask .., _ => nofun
  exact this _ (Starts.rnd _ _ _ 6).bind.bind

/-! The premises of prints on pack, check and sim hold for ours. -/
theorem quick (cl f) : Quick (mkB cl) f := ⟨fun _ _ _ h => (pack_dp _ h ..).pg, fun _ _ _ h => (check_dp _ h ..).pg⟩
open Mk SealProver ApprovalWords in
theorem sim_ne (cl f x po co τ cs) : ((mkB cl).sim f x po co τ).2 cs ≠ [0] := fun h => by
  have : ∀ T b n i, (Mk.msg T x b n i).length % 2 = 0 := fun T b n i => by
    unfold Mk.msg SealProver.msg m1
    repeat' split
    all_goals simp only [wbs_len, ubs_len] <;> omega
  replace h := congrArg (·.length % 2) ((congrArg (fun s => (s f x po co τ).2 cs) simF_eq).symm.trans h)
  simp only [simB, Mk.body, shown] at h
  split at h
  · rw [this] at h; cases h
  · cases h
end ByteValidator.Witness
#print axioms ByteValidator.Witness.grab_met
#print axioms ByteValidator.Witness.stray_met
#print axioms ByteValidator.Witness.mute_met
#print axioms ByteValidator.Witness.ours_call
#print axioms ByteValidator.Witness.check_calls
#print axioms ByteValidator.Witness.quick
#print axioms ByteValidator.Witness.sim_ne
