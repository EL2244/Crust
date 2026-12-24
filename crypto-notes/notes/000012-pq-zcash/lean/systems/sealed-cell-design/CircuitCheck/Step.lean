import CircuitCheck.Authority
import CircuitCheck.Table
import Recursion.Picks
import CellSpec.KeyedHashChunks
/-! The checker for the frame of a step (A.1): the rank, the children's statements, the trapdoor branch and the step's own statement.
The verifiers, Bind, the pads and the fold are checked against the program of Table.lean. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell ClearedLeafRows Recursion
variable [X : Ctx] (P : Cell.Par)
structure Child (α : Type) where
  (id rank : α) (root st : D α)
  (pick acc : List α)
def Child.e (c : Child Kv) (w : Wv) : Child K := ⟨c.id.e w, c.rank.e w, c.root.e w, c.st.e w, Leaf.ev w c.pick, Leaf.ev w c.acc⟩
def Child.l {α} (c : Child α) : List α := c.st.l ++ [c.id, c.rank] ++ c.pick ++ c.acc
instance : Inhabited (Child Kv) := ⟨⟨default, default, default, default, [], []⟩⟩
def St (id rank : K) (reg root : Dg) (acc : List K) : Dg := KHw (kd P "agg") ([id, rank] ++ reg.l ++ root.l ++ acc)
structure ChildOk (s : Slot) (reg : Dg) (rank : K) (c : Child K) : Prop where
  id : ∃ j < s.ids.length, c.id = n64 (s.ids.getD j 0) ∧ c.pick = unitVec s.ids.length j
  below : c.rank.toNat < rank.toNat
  band : match s.exact with | some x => c.rank = n64 x | none => s.least < 2 ^ 64 → s.least ≤ c.rank.toNat
  st : c.st = St P c.id c.rank reg c.root c.acc
def bandG (s : Slot) (r : Kv) : C fun w => match s.exact with | some x => r.e w = n64 x | none => s.least < 2 ^ 64 → s.least ≤ nn r w :=
  match s.exact with
  | some x => do let ⟨h⟩ ← eqk r (ck (n64 x)); pure ⟨by sp; rw [h, e_ck]⟩
  | none => if h : s.least = 0 then pure ⟨fun _ _ _ => by omega⟩ else do
    let ⟨h⟩ ← atMost 16 (ck (n64 s.least)) r; pure ⟨by sp; intro a; rwa [nn, e_ck, toNat64 a] at h⟩
def childG (s : Slot) (reg : D Kv) (rank : Kv) : G (Child Kv) fun c w => ChildOk P s (reg.e w) (rank.e w) (c.e w) := do
  let ⟨(id, pick), h1⟩ ← pickId s.ids
  let r ← nw; let g ← nd; let root ← nd; let a ← many nw s.acc; let acc := (List.range s.acc).map a
  let ⟨st, h2⟩ ← KHwG newCP (cd (kd P "agg")) ([id, r] ++ g.l ++ root.l ++ acc); let ⟨h3⟩ ← eqd g reg
  let ⟨l, h4⟩ ← less 16 r rank; let ⟨h5⟩ ← isB l true; let ⟨h6⟩ ← bandG s r
  pure ⟨⟨id, r, root, st, pick, acc⟩, by
    sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd] at h2
    exact ⟨h1, show nn r w < nn rank w by simpa [h4] using h5, h6, by rw [St, ← h3]; exact h2 trivial⟩⟩
structure Frame (α β : Type) where
  (reg root out t0 t1 : D α) (rank : α)
  kid : Nat → Child α
  acc : List α
  /-- the registers of the program, with the words of the children's proofs -/
  regs : β
def Frame.e (f : Frame Kv (Array Lc)) (w : Wv) : Frame K (Reg → T) :=
  ⟨f.reg.e w, f.root.e w, f.out.e w, f.t0.e w, f.t1.e w, f.rank.e w, fun i => (f.kid i).e w, Leaf.ev w f.acc, values f.regs w⟩
def Frame.inputs {α β} (f : Frame α β) (zero one : α) (n : Nat) : List α := [zero, one] ++ f.reg.l ++ [f.rank] ++ ((List.range n).flatMap fun i => (f.kid i).l) ++ f.acc
/-- y = the public words; out = the output of the application -/
structure FrameOk (e : Entry) (y : Nat → K) (f : Frame K (Reg → T)) : Prop where
  st : (⟨y 1, y 2, y 3, y 4⟩ : Dg) = St P (n64 e.id) f.rank f.reg f.root f.acc ∧ y 5 = n64 e.id ∧ y 6 = f.rank ∧ y 7 = 0
  band : e.lo < 2 ^ 64 → e.hi < 2 ^ 64 → e.lo ≤ f.rank.toNat ∧ f.rank.toNat ≤ e.hi
  kids : ∀ i < e.kids, ChildOk P (e.slot i) f.reg f.rank (f.kid i)
  root : f.root = f.out ∨ e.trapdoor ∧ Cell.H P "td" (f.t0.l ++ f.t1.l) = Z
  acc : e.kids = 0 → f.acc = e.fixed
  /-- the program that verifies the children and folds their claims into acc accepts -/
  recursion : Accepts e.wide (e.program P.net) (f.inputs 0 1 e.kids) f.regs
def ownBand (lo hi : Nat) (r : Kv) : C fun w => lo < 2 ^ 64 → hi < 2 ^ 64 → lo ≤ nn r w ∧ nn r w ≤ hi :=
  if h : lo = hi then do let ⟨e⟩ ← eqk r (ck (n64 lo)); pure ⟨by sp; intro a _; rw [nn, e, e_ck, toNat64 a]; omega⟩
  else do
    let ⟨a⟩ ← atMost 16 (ck (n64 lo)) r; let ⟨b⟩ ← atMost 16 r (ck (n64 hi))
    pure ⟨by sp; intro x y; simp only [nn, e_ck, toNat64 x, toNat64 y] at *; exact ⟨a, b⟩⟩
def trapG (on : Bool) (out : D Kv) : G (D Kv × D Kv × D Kv) fun r w => r.1.e w = out.e w ∨ on ∧ Cell.H P "td" ((r.2.1.e w).l ++ (r.2.2.e w).l) = Z :=
  if h : on then do
    let root ← nd; let t0 ← nd; let t1 ← nd; let ⟨y, hy⟩ ← Cell.HG P "td" (t0.l ++ t1.l); let sim ← bit
    let ⟨a⟩ ← eqIfD sim.not root out; let ⟨b⟩ ← eqIfD sim y (cd Z)
    pure ⟨(root, t0, t1), by
      sp; rw [ev_app, ev_l, ev_l] at hy; revert a b; rw [not_b, e_cd]; cases sim.b w <;> intro a b
      exacts [.inl (a rfl), .inr ⟨h, hy ▸ b rfl⟩]⟩
  else pure ⟨(out, cd Z, cd Z), fun _ _ => .inl rfl⟩
/-- Marks 2i and 2i + 1 enclose child i, those from parts on enclose the fold's parts in copies, and head is the first block of the step's own statement. -/
def frameG {α} {R : (Nat → D Kv) → D Kv × α → Wv → Prop} (e : Entry) [HX e.wide] (m : Marks) (parts head : Nat) (app : (k : Nat → D Kv) → G (D Kv × α) (R k)) :
    G (Frame Kv (Array Lc) × α) fun r w => FrameOk P e (fun j => w (X.o + j)) (r.1.e w) ∧ R (fun i => (r.1.kid i).root) (r.1.out, r.2) w := do
  let reg ← nd; let rank ← nw; let ⟨h1⟩ ← ownBand e.lo e.hi rank
  let ⟨c, h2⟩ ← each (fun i (c : Child Kv × Nat × Nat × Nat) w => ChildOk P (e.slot i) (reg.e w) (rank.e w) (c.1.e w)) (fun i => do
    jump m (2 * i); let ⟨c, h⟩ ← childG P (e.slot i) reg rank; let p ← here; jump m (2 * i + 1); pure ⟨(c, p), h⟩) e.kids
  let kid := fun i => (c i).1
  let ⟨out, h3⟩ ← app fun i => (kid i).root
  let ⟨t, h4⟩ ← trapG P e.trapdoor out.1
  let acc := if e.kids = 0 then e.fixed.map ck else (wordsAt head (10 + e.acc)).drop 10
  let start ← here; let f : Frame Kv (Array Lc) := ⟨reg, t.1, out.1, t.2.1, t.2.2, rank, kid, acc, #[]⟩
  let ⟨regs, h6⟩ ← programG e.wide (fun k => if k < e.kids then (c k).2 else if k = e.kids then start else m (parts + (k - e.kids - 1))) (e.program P.net) (f.inputs (ck 0) (ck 1) e.kids)
  modify fun s => { s with nh := head }
  let ⟨st, h5⟩ ← KHwG newCP (cd (kd P "agg")) ([ck (n64 e.id), rank] ++ reg.l ++ t.1.l ++ acc)
  let ⟨u1⟩ ← eqd (vd (X.o + 1)) st; let ⟨u5⟩ ← eqk (vr (X.o + 5)) (ck (n64 e.id)); let ⟨u6⟩ ← eqk (vr (X.o + 6)) rank; let ⟨u7⟩ ← eqk (vr (X.o + 7)) (ck 0)
  pure ⟨({ f with regs }, out.2), by
    sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, e_vr] at h5 u5 u6 u7
    refine ⟨⟨⟨?_, u5, u6, u7⟩, h1, h2, h4, fun z => ?_, ?_⟩, h3⟩
    · exact Eq.trans (by simp only [vd, D.e, e_vr]) (u1.trans (h5 trivial))
    · simp only [Frame.e, f, acc, z, if_true, Leaf.ev, List.map_map]; exact (List.map_congr_left fun _ _ => e_ck ..).trans (List.map_id _)
    · convert h6 using 1; swap; rfl
      simp only [Frame.inputs, Frame.e, Child.l, Child.e, ev_app, ev_l, ev_cons, ev_nil, e_ck]
      simp only [f, Leaf.ev, List.map_flatMap, List.map_append, List.map_cons, List.map_nil, D.l, D.e]⟩
end SealedCell.Check
