import WalletProgram.BlockPartLocal
import HostLayer.MinedBlockTheorems
/-! The block part on mined chains: Truth, Sound, and what is held. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
variable (cf : Conf) (st : Bool)
def cutB (x : ByteArray) : ByteArray × ByteArray := (dec x).getD default
/-- the record at length l below, as the program reads it -/
def blkOf (r : Rec) (l : Nat) : Bk := let y := cutB r.x
  if !st then keep cf r.hd r.b y.2 l else if l < cf.birth then ⟨r.hd.id, r.hd.anc, [], [], [], [], 0, none, [], []⟩ else
  let z := ((blkC (cf.d.sel (cf.d.hi l)).P).parse y.1.toList).getD ([], []); keep cf r.hd (addM cf.d.o ((HeaderBytes.unw z.1).map (·.1)) z.2 y.2) y.2 l
def chOf : List Rec → Ch (env cf st).sys | [] => [] | r :: M => (ConsentProgram.hdOf (E := env cf st) r.hd, blkOf cf st r M.length) :: chOf M
open Classical in
noncomputable def tru (Mi : List Rec → Prop) (i : W) : Option (Ch (env cf st).sys) := if h : ∃ M, Mi M ∧ tipM M = i then some (chOf cf st h.choose) else none
/-- any bytes under a mined header, whose listed calls do not collide with the mined bytes' -/
def Served (Mi : List Rec → Prop) (h : Hdr) (x : ByteArray) : Prop := ∃ r M, Mi (r :: M) ∧ h = r.hd ∧ h.height = M.length ∧
  (∀ c, ¬Clash cf.d.o (HeaderBytes.calls (cf.d.sel c).P cf.d.o (cutB x).1.toList) (HeaderBytes.calls (cf.d.sel c).P cf.d.o (cutB r.x).1.toList)) ∧
  HeaderBytes.Apart (oL cf.d) (laneD (cutB x).2.toList) (laneD (cutB r.x).2.toList) ∧ ∀ c ∈ laneD (cutB r.x).2.toList, FixedLane.prim.H c.1 c.2 ≠ .z
variable {cf st} {Mi : List Rec → Prop} {op} (m : Mined cf.d Mi op) (hasLane : cf.d.builtLane.isSome = true) (n : ChainCircuits.NumInj cf.d.o) (ok : ∀ c, (cf.d.sel c).P.Ok)
theorem chOf_len : ∀ M, (chOf cf st M).length = M.length | [] => rfl | _ :: M => congrArg (· + 1) (chOf_len M)
theorem chOf_blks : ∀ M, blks ((chOf cf false M).map (·.2)) = M.map (·.b) | [] => rfl | r :: M => congrArg (r.b :: ·) (chOf_blks M)
theorem keep_eq {h b l} {x y : ByteArray} (e : (FixedLane.wire x).map ({ · with cnt := 0, st := 0 }) = (FixedLane.wire y).map ({ · with cnt := 0, st := 0 })) : keep cf h b x l = keep cf h b y l := by
  have r (z : ByteArray) (hs) : (TransparentLane.reads FixedLane.cz).secs ((TransparentLane.cutG z.toList).1, hs, []) = (TransparentLane.reads { FixedLane.cz with dec := fun _ => FixedLane.wire z }).secs ([], hs, []) := rfl
  simp only [keep, Reads.ins, r]; cases a : FixedLane.wire x <;> cases c : FixedLane.wire y <;> simp only [a, c, Option.map, Option.some.injEq, reduceCtorEq] at e
  · rfl
  · rename_i u v; obtain ⟨⟩ := u; obtain ⟨⟩ := v; cases e; rfl
include m
theorem tru_iff {i L} : tru cf st Mi i = some L ↔ ∃ M, Mi M ∧ tipM M = i ∧ L = chOf cf st M := by
  unfold tru; split <;> rename_i h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, (Option.some.inj e).symm⟩, fun ⟨M, a, b, e⟩ => ?_⟩
    rw [e, m.ids h.choose_spec.1 a (h.choose_spec.2.trans b.symm)]
  · exact ⟨nofun, fun ⟨M, a, b, _⟩ => absurd ⟨M, a, b⟩ h⟩
theorem truth : Truth (S := (env cf st).sys) (tru cf st Mi) := by
  refine ⟨(tru_iff m).2 ⟨[], m.nil, rfl, rfl⟩, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨M, a, rfl, e⟩ := (tru_iff m).1 h <;> cases M <;> cases e
  · exact ⟨rfl, (tru_iff m).2 ⟨_, (m.down a).1, (m.down a).2.1.symm, rfl⟩⟩
  · rfl
include hasLane n ok
/-- InOk, blocks -/
theorem soundF {h x} (s : Served cf Mi h x) : Sound (tru cf false Mi) (ConsentProgram.hdOf (E := env cf false) h, readF cf h x) := by
  obtain ⟨r, M, a, rfl, -, c1, c2, c3⟩ := s; have cx (z) : cutX cf.d z = cutB z := by simp only [cutX, hasLane, ite_true, cutB]
  intro L b t e; obtain ⟨M', a', p, rfl⟩ := (tru_iff m).1 t; cases m.ids a' (m.down a).1 (p.trans (m.down a).2.1)
  refine (tru_iff m).2 ⟨_, a, rfl, ?_⟩
  obtain ⟨y, dy, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨z, sz, e⟩ := Option.bind_eq_some_iff.1 e; cases e; rw [chOf_blks] at sz
  have S := sound_full m n ok ⟨r, M, x, a, rfl, by simpa only [cx] using c1, by simpa only [cx] using c2, by simpa only [cx] using c3⟩ _ z.2
    ((WalletNet.tru_iff m).2 ⟨M, (m.down a).1, (m.down a).2.1.symm, rfl⟩) (by rw [map_map]; exact congrArg (Option.map (·.2)) sz)
  obtain ⟨M', a', p, e⟩ := (WalletNet.tru_iff m).1 S; cases m.ids a' a p; have eb : z.2 = r.b := (Prod.mk.inj (cons.inj e).1).2
  obtain ⟨-, -, s, t⟩ := m.down a; have w := ((spv_inv sz).1 hasLane).trans ((spv_inv t).1 hasLane).symm; have l := (m.lane a hasLane).1; rw [cx] at w l; rw [cx] at w
  have ey : cutB x = y := by rw [cutB, dy]; rfl
  rw [eb, length_map, chOf_len, ← ey, keep_eq (ds_bind l w c2 c3).2]; rfl
/-- InOk, feed: no premise on the engine but the header's work -/
theorem soundS {h x ch B} (s : Served cf Mi h x) (e : readS cf h x ch = some B) : ∃ L, tru cf true Mi h.id = some ((ConsentProgram.hdOf (E := env cf true) h, B) :: L) := by
  obtain ⟨r, M, a, rfl, ht, c1, c2, c3⟩ := s; have cx (z) : cutX cf.d z = cutB z := by simp only [cutX, hasLane, ite_true, cutB]
  refine ⟨chOf cf true M, (tru_iff m).2 ⟨_, a, rfl, congrArg (· :: _) (Prod.ext rfl ?_)⟩⟩
  simp only [readS, Option.ite_none_left_eq_some, ne_eq, Decidable.not_not, ht] at e; obtain ⟨l, e⟩ := e; simp only [l] at e
  simp only [blkOf, Bool.not_true, Bool.false_eq_true, ite_false]; split at e <;> rename_i g
  · rw [if_pos g]; exact (Option.some.inj e).symm
  rw [if_neg g]; obtain ⟨y, dy, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨dy, t⟩ := Option.filter_eq_some_iff.1 dy; obtain ⟨z, pz, rfl⟩ := Option.map_eq_some_iff.1 e; replace pz := (Option.filter_eq_some_iff.1 pz).1
  have ey : cutB x = y := by rw [cutB, dy]; rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at t; subst ey
  obtain ⟨_, _, _, c, -⟩ := (WalletNet.good m ok a).2 r M rfl; rw [cx] at c
  have e1 := (HeaderBytes.rootOf_bind n (ok _).on (ok _).C.1 t.2 (LedgerRules.Safe.block_root c)).resolve_right (c1 _)
  obtain ⟨-, -, s, u⟩ := m.down a; have w := (spv_inv u).1 hasLane; have l := (m.lane a hasLane).1; rw [cx] at w l
  have w' : (lnK cf.d).word (cutB x).2.toList = r.hd.laneH := by have := t.1; rwa [show (netK cf.d).laneW _ = if cf.d.builtLane.isSome then _ else _ from rfl, if_pos hasLane] at this
  have d := ds_bind l (w'.trans w.symm) c2 c3
  rw [← e1, pz, keep_eq d.2]; simp only [addM, d.1, Option.getD_some]
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.soundF
#print axioms WalletNet.PlanLaws.soundS
