import RecursiveGate.RegistryGate
import RecursiveGate.CompiledCheck
import RecursiveGate.SingleCallJoin
import RecursiveGate.ChildLog
import LedgerRules.ChildOrderTest
/-! The end theorems. The bound good is for an ideal cipher, and the theorems on real logs assume extraction. Lean does not derive that assumption from the bound. Doing so would take the random-oracle heuristic, and also that the log holds the calls of every decoded table and that the descent ends (Holds). -/
namespace RecursiveGate
open TowerProofs RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate.RootCheck DerivationTables
theorem Rd.Lk.dedup {T : Rd} [DecidableEq (ℕ × Asg)] : ∀ {l}, T.Lk l → T.Lk l.dedup
  | [], h => h
  | x :: l, h => by
    by_cases m : x ∈ l; exact List.dedup_cons_of_mem m ▸ h.2.dedup
    rw [List.dedup_cons_of_notMem m]; exact ⟨fun s m => (h.1 s m).imp fun _ => .imp_left List.mem_dedup.2, h.2.dedup⟩
namespace Gt
variable (g : Gt) (Ex : ℕ → Asg → Prop) (D : Finset (Rows.In × ChildLayoutSteps.Cell))
/-- the step event -/
def Good : Prop := g.R.Step (CipherLift.W D) ∧ g.R.Last (· ∈ CipherLift.W D)
/-- D shows real BLAKE3, is good, holds the calls of the messages C and the block calls of the tables that it decodes from n down, and this ends -/
def Holds (C : List (List TowerField.K)) (n : Nm) : Prop := (CipherLift.Shows D realC ∧ g.Good D) ∧ (∀ x ∈ C, WB realC (CipherLift.Has D) (wi x, xo realC (wi x))) ∧ ∀ v, g.R.Named (· ∈ CipherLift.W D) n v → CipherLift.Unf g.R (g.rd Ex) g.Calls D n.id v
/-- ONE table is named by n's run, and it heads the tree -/
def Gives (n : Nm) : Prop := ∃! v, g.R.Named (· ∈ CipherLift.W D) n v ∧ ∃ X, g.End Ex (· ∈ CipherLift.W D) X n v
variable {g Ex D} (t : g.ok = true)
include t
/-- STEP: ONE ideal cipher, both ways, any Q -/
theorem good (Q : ℕ) : CipherLift.bun.ideal.Rare (¬ g.Good ·) ∅ Q (BlakeCipher.ρ * (Q / 2 ^ 131 + (2053 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256)) := CipherLift.good_rare (okR_ok (sp t).1) Q
theorem gives {C n r i j} (f : topB g.key g.S r i j = true) (e : n.id = i) (h : g.Holds Ex D C n) (a : g.R.Acc (WB realC (CipherLift.Has D)) n) : g.Gives Ex D n := by
  subst e; have z : (g.rd Ex).nar n.id = id := funext fun _ => if_neg (by simp only [topB, Bool.and_eq_true, Bool.not_eq_true'] at f; exact Bool.eq_false_iff.1 f.1.2); have o : g.R.Ok := okR_ok (sp t).1
  obtain ⟨b, v, ⟨x, X, y⟩, -⟩ := CipherLift.joinC (T := g.rd Ex) (fun _ _ => rfl) h.1.1 h.1.2 o a (by rw [z]; exact h.2.2)
  have := Rg.joinL o (reads Ex t) h.1.2.2.1 b x y; rw [z] at this; exact ⟨v, ⟨x, X, this⟩, fun _ u => u.1.one h.1.2.2.1 o x⟩
/-- the root check, node test and join on bytes, pool and block form -/
theorem gate_bytes {top one many o blk s e} (b : rootB g.key g.k g.S top one many = true) (c : Check g.key g.k g.S top one many o blk s e = true) : let r := rgy g.key g.k g.S top one; let h := xof realC
    ∃ a ws, parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name h g.R g.V e o r one many blk a ws
      n.id = idH r one many blk ws ∧ ∀ Ex D, g.Holds Ex D (calls h g.R g.V e o r one many blk a ws) n → g.Gives Ex D n := by
  obtain ⟨a, ws, p, q, u⟩ := Check_ok (sp t).1 b c; have i := (u (fun _ => True) fun _ _ => trivial).1
  refine ⟨a, ws, p, q, i, fun Ex D h => ?_⟩; simp only [rootB, Bool.and_eq_true] at b
  obtain ⟨j, f⟩ : ∃ j, topB g.key g.S (rgy g.key g.k g.S top one) (idH (rgy g.key g.k g.S top one) one many blk ws) j = true := by unfold idH; split_ifs; exacts [⟨_, b.1.1.1⟩, ⟨_, b.1.1.2⟩, ⟨_, b.1.2⟩]
  exact gives t f i h (u _ h.2.1).2.1
variable (g) in
def Vf := vfS g.key g.k g.S (xof realC) g.V
variable {r : Rgy} {o P p e j} (f : topB g.key g.S r r.top j = true) (c : nodeR o P r true e g.Vf p = true)
variable (g r o P p e) in
/-- name and messages of the node's check -/
def nm : Nm × List (List TowerField.K) := (name (xof realC) g.R g.V e o r 0 0 true (anc o p) (opens o P p), calls (xof realC) g.R g.V e o r 0 0 true (anc o p) (opens o P p))
attribute [local irreducible] name calls nodeR digest Gives WB Rg.Acc topB in
include f c in
/-- If the validator accepts a block proof, then under Holds its run has the top id and the expected digest, and names one table, which heads the tree -/
theorem nodeDigest : let n := g.nm r o P p e; g.Holds Ex D n.2 n.1 → n.1.id = r.top ∧ uD n.1.d = digest o r true (anc o p) (opens o P p) e ∧ g.Gives Ex D n.1 := fun h =>
  have a := top_ok (sp t).1 f; have ⟨i, d, u, _⟩ := nodeR_ok (R := g.R) (V := g.V) (B := WB realC (CipherLift.Has D)) rfl a.1 a.2 c h.2.1; ⟨i, d, gives t f i h u⟩
variable (g Ex) (B : Log Wi ChildLayoutSteps.Cell)
/-- THE PREMISE (no chance): B has no collision, holds Check's real messages, names a table for the run and is good at the nodes below, which end -/
def Loc (C : List (List TowerField.K)) (n : Nm) : Prop := ¬ sig.Col B ∧ (∀ x ∈ C, B (wi x, xo realC (wi x))) ∧ (g.R.Acc B n → ∃ v X, g.R.Named B n v ∧ g.R.Gd (g.rd Ex) B X n.id v)
/-- THE END: l = THE table of n's run, with n's statement and header, and the DISTINCT named tables below it; rows, frames, each slot shown further down -/
def Lists (n : Nm) (l : List (ℕ × Asg)) : Prop := ∃ v X L, l = (n.id, v) :: L ∧ ((∀ u, g.R.Named B n u ↔ u = v) ∧ Rg.Shows n v ∧ (g.rd Ex).hd n.id v = n.m ∧ L.Nodup) ∧ (g.rd Ex).Lk l ∧ ∀ y ∈ l, g.R.In (g.rd Ex) B X (n.id, v) y ∧ g.Frame y.1 y.2
variable {g Ex B}
omit t in
theorem Holds.loc {C n} (h : g.Holds Ex D C n) : g.Loc Ex (· ∈ CipherLift.W D) C n := ⟨h.1.2.2.1, fun x m => CipherLift.holds h.1.1 (h.2.1 x m), fun a => have ⟨_, f⟩ := Rg.finds h.1.2.1
  have ⟨X, y⟩ := (h.2.2 _ (f n a)).gd (fun _ _ => rfl) h.1.1 h.1.2 a.1; ⟨_, X, f n a, y⟩⟩
theorem lists {C n r i j} (f : topB g.key g.S r i j = true) (e : n.id = i) (h : g.Loc Ex B C n) (a : g.R.Acc B n) : ∃ l, g.Lists Ex B n l := by
  subst e; have z : (g.rd Ex).nar n.id = id := funext fun _ => if_neg (by simp only [topB, Bool.and_eq_true, Bool.not_eq_true'] at f; exact Bool.eq_false_iff.1 f.1.2); have o : g.R.Ok := okR_ok (sp t).1
  obtain ⟨v, X, x, y⟩ := h.2.2 a; have := Rg.joinL o (reads Ex t) h.1 a x (by rw [z]; exact y); rw [z] at this; obtain ⟨s, L, k, u⟩ := this
  classical refine ⟨_, v, X, L.dedup, rfl, ⟨fun _ => ⟨(·.one h.1 o x), (· ▸ x)⟩, s, ?_, L.nodup_dedup⟩, ⟨fun s m => (k.1 s m).imp fun _ => .imp_left List.mem_dedup.2, k.2.dedup⟩,
    fun w m => have u := u w (List.cons_subset_cons _ L.dedup_subset m); ⟨u, frames t u.2.1 u.2.2.1⟩⟩
  cases y with | mk y => exact ((((reads Ex t _ a.1).1 _ (u _ (.head _)).2.2.1).1).mono y.1).uniq h.1 a.2.2.1 s.d
/-- ROOT + NODE + JOIN on the bytes of the compiled Check, any registry: the tables meet the rows of the hashed files; the statement does not fix what rows and ports mean -/
theorem gateL {top one many o blk s e} (b : rootB g.key g.k g.S top one many = true) (c : Check g.key g.k g.S top one many o blk s e = true) : let r := rgy g.key g.k g.S top one; let h := xof realC
    ∃ a ws, parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name h g.R g.V e o r one many blk a ws
      n.id = idH r one many blk ws ∧ ∀ Ex B, g.Loc Ex B (calls h g.R g.V e o r one many blk a ws) n → ∃ l, g.Lists Ex B n l := by
  obtain ⟨a, ws, p, q, u⟩ := Check_ok (sp t).1 b c; have i := (u (fun _ => True) fun _ _ => trivial).1
  refine ⟨a, ws, p, q, i, fun Ex D h => ?_⟩; simp only [rootB, Bool.and_eq_true] at b
  obtain ⟨j, f⟩ : ∃ j, topB g.key g.S (rgy g.key g.k g.S top one) (idH (rgy g.key g.k g.S top one) one many blk ws) j = true := by unfold idH; split_ifs; exacts [⟨_, b.1.1.1⟩, ⟨_, b.1.1.2⟩, ⟨_, b.1.2⟩]
  exact lists t f i h (u _ h.2.1).2.1
attribute [local irreducible] name calls nodeR digest Lists WB Rg.Acc topB in
include f c in
/-- If the validator accepts a block proof, then under Loc its run has the top id and the expected digest, and gives a list of tables as in Lists -/
theorem nodeK : let n := g.nm r o P p e; g.Loc Ex B n.2 n.1 → n.1.id = r.top ∧ uD n.1.d = digest o r true (anc o p) (opens o P p) e ∧ ∃ l, g.Lists Ex B n.1 l := fun h =>
  have a := top_ok (sp t).1 f; have ⟨i, d, u, _⟩ := nodeR_ok (R := g.R) (V := g.V) (B := B) rfl a.1 a.2 c h.2.1; ⟨i, d, lists t f i h u⟩
variable (g) in
/-- the block calls of the table lie in Cs -/
def Blocks (Cs : Cu → Prop) (i : ℕ) (w : Asg) : Prop := ∀ u, g.Calls i w u → Cs u
end Gt
variable [S : DerivationTables.Shp] (c : CompiledCircuits.Cfg) (z : DerivationTables.Fs) (ct a) (key : LedgerRules.ChainCircuits.W4)
/-- THE TEST for the hash-signer registry: the design's test, the registry test, the node's records, the order of the history child -/
def recAll : Bool := (recWide c z ct key && fitB && (gtH c z ct a key).ok) && (rootB key z.k (reg z.b) 65 11 7 && CompiledCircuits.MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP c.chid)) rung(62, 82))
variable {c z ct a key}
theorem trH {B Cs G n l} (u : fitB = true) (t : (gtH c z ct a key).ok = true) (s : Same Cs G) : let g := gtH c z ct a key; g.Lists (g.Blocks Cs) B n l → TrH c z G l :=
  fun ⟨_, _, _, _, _, y, m⟩ => endH u t (fun _ _ e b => s.logs (e ▸ b)) y fun _ u => (m _ u).1
/-- the hash-signer registry: Tree at the node's digest; G = the child's view of the calls Cs -/
theorem treeG {r o P p e j B Cs G} (u : fitB = true) (t : (gtH c z ct a key).ok = true) (s : Same Cs G) : let g := gtH c z ct a key; let n := g.nm r o P p e; let Ex := g.Blocks Cs
    r.top = 65 → topB key g.S r 65 j = true → nodeR o P r true e g.Vf p = true → g.Loc Ex B n.2 n.1 → ∃ l, (Tree c z l G (digest o r true (anc o p) (opens o P p) e) ∧ TrH c z G l) ∧ g.Lists Ex B n.1 l := by
  intro g n Ex q f k h; obtain ⟨i, d, l, w⟩ := Gt.nodeK t (q ▸ f) k h; have y := trH u t s w; obtain ⟨v, X, L, rfl, x, -⟩ := id w; refine ⟨_, ⟨?_, y⟩, w⟩; rw [i, q] at y ⊢; rw [← d, ← x.2.1.d]; exact y.tree
variable {Cs G} (t : recAll c z ct a key = true) (s : Same Cs G)
include t s
/-- For the registry: the node; one list of calls: the real calls Cs -/
theorem nodeH {o P p e} : let g := gtH c z ct a key; let r := rgy key z.k g.S 65 11; let n := g.nm r o P p e; let Ex := g.Blocks Cs; let B := WB realC Cs
    recWide c z ct key = true ∧ (nodeR o P r true e g.Vf p = true → g.Loc Ex B n.2 n.1 → ∃ l, (Tree c z l G (digest o r true (anc o p) (opens o P p) e) ∧ TrH c z G l) ∧ g.Lists Ex B n.1 l) := by
  simp only [recAll, rootB, Bool.and_eq_true] at t; exact ⟨t.1.1.1, treeG t.1.1.2 t.1.2 s rfl t.2.1.1.1.1⟩
/-- For the registry: the bytes of Check, pool (11, 7) and block form (65): ports and rows are those that recWide reads -/
theorem gateH {o blk y e} : let g := gtH c z ct a key; let r := rgy key z.k g.S 65 11; let h := xof realC; let Ex := g.Blocks Cs; let B := WB realC Cs
    Check key z.k g.S 65 11 7 o blk y e = true → recWide c z ct key = true ∧ ∃ b ws, parse y = some (b, ws) ∧ form o r blk b ws e = true ∧ let n := name h g.R g.V e o r 11 7 blk b ws
      n.id = idH r 11 7 blk ws ∧ (g.Loc Ex B (calls h g.R g.V e o r 11 7 blk b ws) n → ∃ l, TrH c z G l ∧ g.Lists Ex B n l) := fun k => by
  simp only [recAll, Bool.and_eq_true] at t; obtain ⟨b, ws, p, q, i, u⟩ := Gt.gateL t.1.2 t.2.1 k; exact ⟨t.1.1.1, b, ws, p, q, i, fun h => (u _ _ h).imp fun _ w => ⟨trH t.1.1.2 t.1.2 s w, w⟩⟩
#print axioms gateH
#print axioms Gt.gateL
#print axioms Gt.nodeK
#print axioms Gt.good
#print axioms Gt.gate_bytes
#print axioms nodeH
end RecursiveGate
