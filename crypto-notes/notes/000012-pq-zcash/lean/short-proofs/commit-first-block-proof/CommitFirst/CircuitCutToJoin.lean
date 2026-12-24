import CommitFirst.AdmissionSeal
import RecursiveGate.SealCut
import RecursiveGate.Ends
/-! Cells that meet the circuit's rows give the table from which the join links down; the node with any leaf check chk in the place of the verifier. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider RecursiveVerifier.NodeText LedgerRules.BackendDecider LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck List
variable {g : Gt} {b : ByteArray} {Cn r0 i rk : ℕ} {h : LayoutChecks.Hint} {v x : ℕ → K}
/-- **dump ⇒ circuit i on a table** -/
theorem rows_end (a : fitF Cn r0 b (g.R.C i) i rk h = true) (u : g.wd i = false) (c : g.cap i ≤ CompiledCircuits.wd (g.R.C i) 2) (R : RelF b (parseF b) Cn v x) :
    g.Rows i (tabOf b Cn h v) ∧ (range' 168 8).map (tabOf b Cn h v) = [1#64, x 0, x 1, x 2, x 3, .ofNat 64 i, .ofNat 64 rk, 0#64] := by
  have S := (fitF_ok a).2 R
  generalize tabOf b Cn h v = w at *
  have p : w 169 = x 0 ∧ w 170 = x 1 ∧ w 171 = x 2 ∧ w 172 = x 3 := ⟨congrArg (·.a) S.pub, congrArg (·.b) S.pub, congrArg (·.c) S.pub, congrArg (·.d) S.pub⟩
  refine ⟨⟨S.one, fun j l => S.bk j (by omega), (if_neg (by simp [u])).mpr S.rows⟩, ?_⟩
  simp only [range', map, Nat.reduceAdd, S.one, S.id, S.rank, S.m7, p.1, p.2.1, p.2.2.1, p.2.2.2]
/-- the slot Vf of the node: bytes = accumulator | proof; chk on the header digest and the proof; decide -/
def VfF (R : RecursiveGate.Rg) (chk : Leaf.Dg → List UInt8 → Bool) (i _rank : ℕ) (d : Leaf.Dg) (e : List UInt8) : Bool := let n := np (R.nb i) (R.ib i) + 1
  3 * n ≤ (wrd e).size && chk d (e.drop (24 * n)) && decF R.k R.C (R.nb i + 2) (R.nb i) (R.ib i) (f3 (acc (R.nb i) (R.ib i) e) n)
variable {r : Rgy} {o : LedgerRules.Ops LedgerRules.ChainCircuits.W4} {e : List UInt8} {P : LedgerRules.ChainCircuits.Par} {p : LedgerRules.ChainCircuits.Pack LedgerRules.ChainCircuits.W4} {chk : Leaf.Dg → List UInt8 → Bool} {Ex : ℕ → Asg → Prop}
/-- Gt.Lists with the head table v given (the protocol names it) -/
def ListsF (g : Gt) (Ex : ℕ → Asg → Prop) (B : Log Wi ChildLayoutSteps.Cell) (n : Nm) (v : Asg) : Prop := ∃ X L, (RecursiveGate.Rg.Shows n v ∧ (g.rd Ex).hd n.id v = n.m ∧ L.Nodup) ∧
  (g.rd Ex).Lk ((n.id, v) :: L) ∧ ∀ y ∈ (n.id, v) :: L, g.R.In (g.rd Ex) B X (n.id, v) y ∧ g.Frame y.1 y.2
def pubs (y : Leaf.Dg) (j : ℕ) : K := y.l.getD j 0
local notation "m" => RootCheck.head e o r 0 0 true (anc o p) (opens o P p)
local notation "d" => digest o r true (anc o p) (opens o P p) e
local notation "n" => (Nm.mk m (RecursiveGate.cD d) [] [] [])
variable (t : g.ok = true) (f : g.top r r.top = true) (k : nodeR o P r true e (VfF g.R chk) p = true)
include t f k
/-- what the node's own tests give -/
theorem node_pre : chk d (e.drop (8 * (r.n - 10))) = true ∧ (m).length ≤ 2048 ∧ (xof realC r.ka m 0).1 = d ∧ w4 m 2 = g.R.key ∧ g.R.dec r.top m = true ∧
    (n).id = r.top ∧ (n).x = 1#64 :: (d).l ++ [.ofNat 64 r.top, .ofNat 64 (r.rk + 2), 0#64] := by
  obtain ⟨⟨F, -, ky, l, u⟩, -⟩ := Gt.tops (fun _ _ => True) t f
  simp only [nodeR, VfF, Bool.and_eq_true, decide_eq_true_eq, show ∀ ws, idOf r true ws = r.top from fun _ => rfl] at k
  obtain ⟨-, ⟨k1, k2⟩, k3⟩ := k
  have q : m = .ofNat 64 r.top :: .ofNat 64 (r.rk + 2) :: (g.R.key.l ++ (LedgerRules.ChainCircuits.encW (o.H LedgerRules.ChainCircuits.DomainTagNumber.it [tree1 o (opens o P p), anc o p])).l ++ acc (g.R.nb r.top) (g.R.ib r.top) e) := by
    rw [acc_eq k1, RootCheck.head, l, R_add]
    exact congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ (by unfold LedgerRules.RecursiveRows.hdr; rw [ky]; rfl) (R_cg fun j _ => by rw [LedgerRules.RecursiveRows.hdr, getD_eq_default _ _ (Nat.le_add_right 10 j), Nat.add_sub_cancel_left])))
  refine ⟨by rw [l, show 8 * (10 + 3 * (g.R.np r.top + 1) - 10) = 24 * (g.R.np r.top + 1) by omega]; exact k2, by rw [head_len (by omega)]; exact u,
    digest_eq (of_decide_eq_true f).2.2.2.2, by rw [q]; rfl, ?_, ?_, by rw [q]; rfl⟩
  · rw [RecursiveGate.Rg.dec, show List.drop 10 m = acc (g.R.nb r.top) (g.R.ib r.top) e by rw [q]; rfl]; exact k3
  · rw [q]; exact Nat.mod_eq_of_lt (by have := F.1.2.1; omega)
variable (a : fitF Cn r0 b (g.R.C r.top) r.top (r.rk + 2) h = true) (c : g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2) (R : RelF b (parseF b) Cn v (pubs (digest o r true (anc o p) (opens o P p) e)))
include a c R
local notation "w" => tabOf b Cn h v
theorem node_rows : g.Rows r.top w ∧ RecursiveGate.Rg.Shows n w := by
  obtain ⟨w1, w2⟩ := rows_end a (of_decide_eq_true f).2.1 c R
  have nx : (n).x = (range' 168 8).map w := by rw [w2, (node_pre t f k).2.2.2.2.2.2]; generalize d = y; rfl
  exact ⟨w1, fun j z => by rw [nx]; simp [z]⟩
variable {B : Log Wi ChildLayoutSteps.Cell} (hb : RootCheck.Has (xof realC) B (r.ka.l ++ RootCheck.head e o r 0 0 true (anc o p) (opens o P p)))
include hb
/-- **The cut under the protocol**: the node accepts, cells v meet the protocol's rows on the digest that the node computed, B holds the header and the messages of the table of v: Gt.kid's end -/
theorem node_kid (hc : ∀ z, WB realC (g.Calls r.top w) z → B z) {q} (s : g.kids r.top = [q] ∧ g.X.tp r.top = false ∧ (g.F r.top).take 4 = ((g.F r.top).drop 4).take 4) :
    g.R.Bad B r.top (g.kd r.top w) m ∨ ∃ y, g.kd r.top w = [y] ∧ (y.id ∈ q ∧ w4 y.1 6 = w4 m 6 ∧ (y.1.getD 1 0).toNat ≤ g.X.hi r.top) ∧
    (y.1.length = 10 + 3 * (g.R.np y.id + 1) ∧ RecursiveGate.cD (xof realC g.X.ka y.1 0).1 = y.2) ∧ g.R.Acc B y ∧ g.R.Tru y ∧ g.R.dec y.id y.1 = true :=
  have ⟨_, p1, p2, p3, p4, _⟩ := node_pre t f k; have ⟨w1, w2⟩ := node_rows t f k a c R
  Gt.kid t (of_decide_eq_true f).1 w1 p1 (p2.trans (congrArg uD w2.d).symm) p3 p4 hc hb s
/-- JOIN under the protocol, B good where the tree goes -/
theorem node_end {X} (cl : ¬ sig.Col B) (y : g.R.Gd (g.rd Ex) B X r.top w) : g.End Ex B X n w := by
  obtain ⟨-, p1, p2, p3, p4, id, -⟩ := node_pre t f k; obtain ⟨w1, s⟩ := node_rows t f k a c R
  have mi := (of_decide_eq_true f).1
  have pa := has_pa p1 hb
  rw [p2] at pa
  obtain ⟨L, z⟩ := RecursiveGate.Rg.tree (okR_ok (Gt.sp t).1) (Gt.reads Ex t) cl y mi w1 (s.d ▸ pa) p3 ((RecursiveGate.Rg.dec_iff (Gt.fine t mi)).1 p4)
  exact ⟨s, L, by rw [id]; exact ⟨z.1, forall_mem_cons.2 ⟨⟨.refl, mi, w1, (congrArg BitVec.toNat (s 5 (by omega))).trans id, y⟩, z.2⟩⟩⟩
/-- the same in the form of the top-level Lists, under its local premise -/
theorem node_lists {X} (cl : ¬ sig.Col B) (y : g.R.Gd (g.rd Ex) B X r.top w) : ListsF g Ex B n w := by
  obtain ⟨s, L, p, u⟩ := node_end t f k a c R hb cl y
  obtain ⟨-, p1, p2, -, -, id, -⟩ := node_pre t f k
  have pa := has_pa p1 hb
  rw [p2] at pa; rw [← id] at y
  classical refine ⟨X, L.dedup, ⟨s, ?_, L.nodup_dedup⟩, ⟨fun s j => (p.1 s j).imp fun _ => .imp_left List.mem_dedup.2, p.2.dedup⟩,
    fun z j => have u := u z (List.cons_subset_cons _ L.dedup_subset j); ⟨u, Gt.frames t u.2.1 u.2.2.1⟩⟩
  cases y with | mk y => exact ((((Gt.reads Ex t _ (u _ (.head _)).2.1).1 _ (u _ (.head _)).2.2.1).1).mono y.1).uniq cl pa s.d
omit hb in
/-- the same on a log D of single calls with Gt.good's event -/
theorem node_log {D} (s : CipherLift.Shows D realC) (gd : g.Good D) (hb : WB realC (CipherLift.Has D) (wi (r.ka.l ++ m), xo realC (wi (r.ka.l ++ m)))) (u : CipherLift.Unf g.R (g.rd Ex) g.Calls D r.top w) :
    ListsF g Ex (· ∈ CipherLift.W D) n w := (u.gd (fun _ _ => rfl) s gd (of_decide_eq_true f).1).elim fun _ y => node_lists t f k a c R (CipherLift.holds s hb) gd.2.1 y
omit t f k a c R hb
open DerivationTables in
/-- H: the Tree at y's digest; G = the history child's view of the calls Cs -/
theorem tree_end [DerivationTables.Shp] {c z ct ad key B Cs G} {y : Nm} (fb : fitB = true) (t : (gtH c z ct ad key).ok = true) (s : Same Cs G) (i : y.id = 65)
    (l : ListsF (gtH c z ct ad key) ((gtH c z ct ad key).Blocks Cs) B y v) : ∃ L, Tree c z ((65, v) :: L) G (uD y.2) ∧ TrH c z G ((65, v) :: L) := by
  obtain ⟨X, L, x, p, q⟩ := l
  have u := endH fb t (fun _ _ e b => s.logs (e ▸ b)) p fun _ u => (q _ u).1
  rw [i] at u; exact ⟨L, by rw [← x.1.d]; exact u.tree, u⟩
end CommitFirst
#print axioms CommitFirst.rows_end
#print axioms CommitFirst.node_kid
#print axioms CommitFirst.node_lists
#print axioms CommitFirst.node_log
#print axioms CommitFirst.tree_end
