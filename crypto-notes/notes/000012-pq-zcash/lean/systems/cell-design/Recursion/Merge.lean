import Recursion.Fold
import Recursion.Picks
import Recursion.Input
import CellSpec.KeyedHashChunks
/-! The merge circuits of the cell design: levels, the children's statements, clearing, the tree of leaves, the verifiers and the accumulator. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Recursion
open TowerField RowChecker Leaf Cell ClearedLeafRows
structure Merge where
  (id k lo hi : Nat)
  /-- the ids that a child may have, each with its band of levels -/
  ch : List (Nat × Nat × Nat)
  (format : Format) (child : Option Format) (shape : Prog.Sh)
  (wide clearing : Bool)
def Merge.ids (n : Merge) := n.ch.map (·.1)
def Merge.childAcc (n : Merge) := Format.words n.child
def Merge.acc (n : Merge) := Format.words (some n.format)
section
open Prog hiding not
/-- Registers: 0, 1, reg, for each child its statement, id, level, pick and accumulator, and the merge's accumulator. -/
def Merge.recursion (n : Merge) : Prog.B Unit := do
  let kdf := if n.shape.keyed then Kdf.tweaks else .level
  let reg := rng 2 4; let mut at' := 6; let mut cl : Array Claim := #[]; let mut b0 : V := #[]; let mut b1 : V := #[]
  for i in [0:n.k] do
    let x := rng at' 6; let pick := rng (at' + 6) n.ch.length; let acc := rng (at' + 6 + pick.size) n.childAcc; at' := at' + 6 + pick.size + acc.size
    if let some c := n.child then cl := cl.push (accClaim c (← Prog.packs acc))
    discard (Prog.emit (.jump i)); let k ← verify kdf n.shape reg x
    b0 := (b0 ++ k.st).push (← Prog.lin [(one, x[4]!), (nT 256, x[5]!)]) ++ k.v1; b1 := b1 ++ k.v2
    cl := cl ++ (← newClaims n.shape.wide k n.format.ib n.ids pick)
  discard (Prog.emit (.jump n.k))
  let out ← (do Prog.wired (b0 ++ b1); foldClaims n.format (n.k + 1) cl #[] #[] : Prog.BT V).run' (← derive kdf 6 n.id reg 0)
  for (a, i) in out.zipIdx do Prog.eq a (at' + i)
end
def Merge.program (n : Merge) : List Op := ((n.recursion.run n.wide).run (#[], 6 + n.k * (6 + n.ch.length + n.childAcc) + n.acc)).2.1.toList
/-- what the two hash modes do differently: the statement, the node over two leaves, and clearing -/
structure Hashes where
  agg : List K → Dg
  join : Dg → Dg → Dg
  Wit : Type
  none : Wit
  Cleared : Dg → Dg → Wit → Prop
structure Kid (α β : Type) where
  (id level : α) (st leaf : D α)
  (pick acc : List α)
  /-- the witness of clearing -/
  wit : β
def Kid.e {β} (c : Kid Kv (Wv → β)) (w : Wv) : Kid K β := ⟨c.id.e w, c.level.e w, c.st.e w, c.leaf.e w, Leaf.ev w c.pick, Leaf.ev w c.acc, c.wit w⟩
def Kid.l {α β} (c : Kid α β) : List α := c.st.l ++ [c.id, c.level] ++ c.pick ++ c.acc
instance {h : Hashes} : Inhabited (Kid Kv (Wv → h.Wit)) := ⟨⟨default, default, default, default, [], [], fun _ => h.none⟩⟩
/-- st is what the child's proof proves, and leaf what the child gives to the tree -/
def KidOk (h : Hashes) (n : Merge) (reg : Dg) (level : K) (c : Kid K h.Wit) : Prop :=
  ∃ j < n.ch.length, c.id = n64 (n.ids.getD j 0) ∧ c.pick = unitVec n.ch.length j ∧
    if n.child.isSome then (n64 (n.ch.getD j default).2.1).toNat ≤ c.level.toNat ∧ c.level.toNat ≤ (n64 (n.ch.getD j default).2.2).toNat ∧ c.level.toNat < level.toNat ∧
      c.st = h.agg ([c.id, c.level] ++ reg.l ++ c.leaf.l ++ c.acc)
    else c.level = 0 ∧ c.acc = [] ∧ if n.clearing then h.Cleared c.st c.leaf c.wit else c.leaf = c.st
/-- node i at height d of the tree over the leaves in their order, in which a node may pass on its left child alone -/
def Joined (h : Hashes) (leaf : Nat → Dg) : Nat → Nat → Dg → Prop
  | 0, i, x => x = leaf i
  | d + 1, i, x => ∃ a b, Joined h leaf d (2 * i) a ∧ Joined h leaf d (2 * i + 1) b ∧ (x = a ∨ x = h.join a b)
structure MergeOut (α β γ : Type) where
  (reg root : D α) (level : α)
  kid : Nat → Kid α β
  acc : List α
  /-- the registers of the program, with the words of the children's proofs -/
  regs : γ
def MergeOut.e {β} (f : MergeOut Kv (Wv → β) (Array Lc)) (w : Wv) : MergeOut K β (Reg → T) :=
  ⟨f.reg.e w, f.root.e w, f.level.e w, fun i => (f.kid i).e w, Leaf.ev w f.acc, values f.regs w⟩
def MergeOut.inputs {α β γ} (f : MergeOut α β γ) (zero one : α) (n : Nat) : List α := [zero, one] ++ f.reg.l ++ ((List.range n).flatMap fun i => (f.kid i).l) ++ f.acc
structure MergeOk (h : Hashes) (n : Merge) (y : Nat → K) (f : MergeOut K h.Wit (Reg → T)) : Prop where
  st : (⟨y 1, y 2, y 3, y 4⟩ : Dg) = h.agg ([n64 n.id, f.level] ++ f.reg.l ++ f.root.l ++ f.acc) ∧ y 5 = n64 n.id ∧ y 6 = f.level ∧ y 7 = 0
  band : (n64 n.lo).toNat ≤ f.level.toNat ∧ f.level.toNat ≤ (n64 n.hi).toNat
  kids : ∀ i < n.k, KidOk h n f.reg f.level (f.kid i)
  root : Joined h (fun i => (f.kid i).leaf) n.k.log2 0 f.root
  recursion : Accepts n.wide n.program (f.inputs 0 1 n.k) f.regs
variable [X : Ctx]
structure Gadgets (h : Hashes) where
  agg : (m : List Kv) → G (D Kv) fun r w => r.e w = h.agg (Leaf.ev w m)
  join : (a b : D Kv) → G (D Kv) fun r w => r.e w = h.join (a.e w) (b.e w)
  cleared : G (D Kv × D Kv × (Wv → h.Wit)) fun r w => h.Cleared (r.1.e w) (r.2.1.e w) (r.2.2 w)
variable {h : Hashes} (g : Gadgets h) (n : Merge)
omit X in theorem mix_pick {w} {p : List Kv} {k j} (e : Leaf.ev w p = unitVec k j) (hj : j < k) (f : Nat → K) : (mixK (p.getD · default) f k).e w = f j := by
  have l : p.length = k := by simpa [unitVec] using congrArg List.length e
  rw [mix_hot (j := j) ⟨hj, fun i hi => ?_⟩ k le_rfl, if_pos hj]
  have := congrArg (·[i]?) e; simpa [Leaf.ev, unitVec, l, hi] using this
def kidG (reg : D Kv) (level : Kv) : G (Kid Kv (Wv → h.Wit)) fun c w => KidOk h n (reg.e w) (level.e w) (c.e w) := do
  let ⟨(id, pick), h1⟩ ← pickId n.ids
  have len : n.ids.length = n.ch.length := List.length_map ..
  if hc : n.child.isSome then
    let band (f : Nat × Nat × Nat → Nat) := mixK (pick.getD · default) (fun j => n64 (f (n.ch.getD j default))) n.ch.length
    let l ← nw; let ⟨a⟩ ← atMost 4 (band (·.2.1)) l; let ⟨b⟩ ← atMost 4 l (band (·.2.2)); let ⟨c, hc'⟩ ← less 4 l level; let ⟨d⟩ ← isB c true
    let r ← nd; let leaf ← nd; let x ← many nw n.childAcc; let acc := (List.range n.childAcc).map x
    let ⟨st, e⟩ ← g.agg ([id, l] ++ r.l ++ leaf.l ++ acc); let ⟨q⟩ ← eqd r reg
    pure ⟨⟨id, l, st, leaf, pick, acc, fun _ => h.none⟩, by
      sp; obtain ⟨j, hj, u, v⟩ := h1; rw [len] at hj v; simp only [ev_app, ev_l, ev_cons, ev_nil, q] at e
      simp only [nn, band, mix_pick v hj] at a b
      exact ⟨j, hj, u, v, by rw [if_pos hc]; exact ⟨a, b, show nn l w < nn level w by simpa [hc'] using d, e⟩⟩⟩
  else if hx : n.clearing then
    let ⟨r, e⟩ ← g.cleared
    pure ⟨⟨id, ck 0, r.1, r.2.1, pick, [], r.2.2⟩, by sp; obtain ⟨j, hj, u, v⟩ := h1; exact ⟨j, len ▸ hj, u, len ▸ v, by rw [if_neg hc, if_pos hx]; exact ⟨e_ck .., rfl, e⟩⟩⟩
  else
    let d ← nd
    pure ⟨⟨id, ck 0, d, d, pick, [], fun _ => h.none⟩, by sp; obtain ⟨j, hj, u, v⟩ := h1; exact ⟨j, len ▸ hj, u, len ▸ v, by rw [if_neg hc, if_neg hx]; exact ⟨e_ck .., rfl, rfl⟩⟩⟩
def treeG (leaf : Nat → D Kv) (lg : Nat) : G (D Kv) fun r w => Joined h (fun i => (leaf i).e w) lg 0 (r.e w) := do
  let ⟨s, hs⟩ ← fold (fun d (s : Nat → D Kv) w => d ≤ lg → ∀ i < 2 ^ (lg - d), Joined h (fun i => (leaf i).e w) d i ((s i).e w)) leaf (fun d s => do
    let ⟨t, ht⟩ ← each (fun i (x : D Kv) w => x.e w = (s (2 * i)).e w ∨ x.e w = h.join ((s (2 * i)).e w) ((s (2 * i + 1)).e w)) (fun i => do
      let c ← bit; let ⟨j, hj⟩ ← g.join (s (2 * i)) (s (2 * i + 1)); let ⟨x, hx⟩ ← seld c (s (2 * i)) j
      pure ⟨x, by sp; rw [hx, hj]; split; exacts [.inr rfl, .inl rfl]⟩) (2 ^ (lg - (d + 1)))
    pure ⟨t, fun w hw ih hn i hi => by
      have e : 2 ^ (lg - d) = 2 * 2 ^ (lg - (d + 1)) := by rw [show lg - d = lg - (d + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      exact ⟨_, _, ih (by omega) _ (by omega), ih (by omega) _ (by omega), ht w hw i hi⟩⟩) lg
  pure ⟨s 0, by sp; exact hs (fun _ _ _ => rfl) le_rfl 0 (by simp)⟩
def mergeG [HX n.wide] (m : Marks) (parts head : Nat) : G (MergeOut Kv (Wv → h.Wit) (Array Lc)) fun f w => MergeOk h n (fun j => w (X.o + j)) (f.e w) := do
  let reg ← nd; let level ← nw; let ⟨h0⟩ ← atMost 4 (ck (n64 n.lo)) level; let ⟨h1⟩ ← atMost 4 level (ck (n64 n.hi))
  let ⟨c, h2⟩ ← each (fun _ (c : Kid Kv (Wv → h.Wit) × Nat × Nat × Nat) w => KidOk h n (reg.e w) (level.e w) (c.1.e w)) (fun i => do
    jump m (2 * i); let ⟨c, h⟩ ← kidG g n reg level; let p ← here; jump m (2 * i + 1); pure ⟨(c, p), h⟩) n.k
  let start ← here; let acc := (wordsAt head (10 + n.acc)).drop 10; let f : MergeOut Kv (Wv → h.Wit) (Array Lc) := ⟨reg, default, level, fun i => (c i).1, acc, #[]⟩
  let ⟨regs, h3⟩ ← programG n.wide (fun k => if k < n.k then (c k).2 else if k = n.k then start else m (parts + (k - n.k - 1))) n.program (f.inputs (ck 0) (ck 1) n.k)
  let ⟨root, h4⟩ ← treeG g (fun i => (c i).1.leaf) n.k.log2
  let ⟨st, h5⟩ ← g.agg ([ck (n64 n.id), level] ++ reg.l ++ root.l ++ acc)
  let ⟨u1⟩ ← eqd (vd (X.o + 1)) st; let ⟨u5⟩ ← eqk (vr (X.o + 5)) (ck (n64 n.id)); let ⟨u6⟩ ← eqk (vr (X.o + 6)) level; let ⟨u7⟩ ← eqk (vr (X.o + 7)) (ck 0)
  pure ⟨{ f with root, regs }, by
    sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_vr, nn] at h0 h1 h5 u5 u6 u7
    refine ⟨⟨Eq.trans (by simp only [vd, D.e, e_vr]) (u1.trans h5), u5, u6, u7⟩, ⟨h0, h1⟩, h2, h4, ?_⟩
    convert h3 using 1; swap; rfl
    simp only [MergeOut.inputs, MergeOut.e, Kid.l, Kid.e, ev_app, ev_l, ev_cons, ev_nil, e_ck]
    simp only [f, Leaf.ev, List.map_flatMap, List.map_append, List.map_cons, List.map_nil, D.l, D.e]⟩
omit X
def checkMerge {h : Hashes} (g : ∀ [Ctx], Gadgets h) (n : Merge) (i : Input) (R : Array RowChecker.Row) :=
  let X := i.any R n.wide; let _ : HX n.wide := ⟨fun _ h => h⟩; i.run R (mergeG g n i.marks i.parts i.head)
theorem merge_sound {h : Hashes} {g : ∀ [Ctx], Gadgets h} {n i f s w} (a : checkMerge g n i (tableB i.g) = .ok (f, s)) (hw : i.ValidAny n.wide w) :
    MergeOk h n (fun j => w (i.o + j)) (f.e w) := Input.run_ok a w hw.v
/-- the standard mode, with c digits for the shard -/
def standard (P : Cell.Par) (c : Nat) : Hashes := ⟨KHw (kd P "agg"), fun a b => Cell.H P "st" (a.l ++ b.l),
  Option FW, none, fun d out u => ∃ x ∈ u, c ≤ 68 → ClearingLeaf P c d out x.nf0 x.rt0 x.nf1 x.rt1 x.u0 x.u1⟩
def standardG (P : Cell.Par) (c : Nat) [Ctx] : Gadgets (standard P c) where
  agg m := do let ⟨r, h⟩ ← KHwG newCP (cd (kd P "agg")) m; pure ⟨r, by sp; rw [h trivial, e_cd]; rfl⟩
  join a b := do let ⟨r, h⟩ ← Cell.HG P "st" (a.l ++ b.l); pure ⟨r, by sp; rw [h, ev_app, ev_l, ev_l]; rfl⟩
  cleared := do let ⟨r, h⟩ ← clearingG P c; pure ⟨(r.1, r.2.1, fun w => some (r.2.2 w)), fun w hw => ⟨_, rfl, fun hc => let ⟨a, b, e⟩ := h w hw hc; a ▸ b ▸ e⟩⟩
end Recursion
#print axioms Recursion.merge_sound
