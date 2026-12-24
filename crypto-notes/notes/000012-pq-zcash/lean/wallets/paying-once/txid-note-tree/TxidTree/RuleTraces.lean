import TxidTree.BlockLayout
import LedgerRules.TermOrder
/-! Instances on terms and one trace for each rule. -/
namespace LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
open Safe
abbrev o := symOps
def n (k : Nat) : Term := .num k
abbrev I : Term := one o
theorem od : Gap.Ord o.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b ne => by
  cases h : a.slt b; cases g : b.slt a
  · exact (ne (Term.slt_total a b h g)).elim
  · exact .inr g
  · exact .inl h⟩
def lf (a b c d : Nat) : Tq Term := let w k := if k = 99 then I else n k; .leaf (w a) (w b) (w c) (w d)
def rds (z : List (Tq Term)) (g : Term) := (z.findSome? (·.find o g)).getD ([], [])
def lvs : Tq Term → List (List Term) | .nil => [] | .leaf a b c d => [[a, b, c, d]] | .quad s t u v => lvs s ++ lvs t ++ lvs u ++ lvs v
/-- g has an absence read in the builder's file -/
def gap (z : List (Tq Term)) (g : Nat) : Bool := (z.flatMap lvs).any fun q => (q.zip q.tail).any fun y => o.lt y.1 (n g) && o.lt (n g) y.2
def pass (off : Nat → Bool) (M l : Nat) (z : List (Tq Term)) (F : List Nat) : Bool := match z with
  | [s, t, u, v] => top o off M l s t u v (F.map n) (rds z) | _ => false
/-- rule k deleted: the file passes, is refused with all rules, and is not the true file -/
def wins (k M l : Nat) (z : List (Tq Term)) (F : List Nat) : Bool := pass (· == k) M l z F && !pass no M l z F && z.map (·.word o) != topQuad o (sortW o (F.map n))
def N : Tq Term := .nil
def B := 2^64
def trueCalls (F : List Nat) : List (Tq Term) := let ks := sortW o (F.map n); (List.range 4).map (bld o ks (depQuad ks))
-- 1 order: a filed word lies in a gap (spend twice)
example : let z := [lf 0 20 10 30, lf 30 99 99 99, N, N]; wins 1 B 0 z [10, 20, 30] ∧ gap z 10 := by decide +kernel
-- 2 a hashed node of end markers; 6 too deep; 9 leaves at two depths: another shape, which only its builder can serve
example : wins 2 B 0 [lf 0 10 20 99, lf 99 99 99 99, N, N] [10, 20] := by decide +kernel
example : wins 6 B 1 [.quad (lf 0 10 99 99) N N N, N, N, N] [10] := by decide +kernel
example : wins 9 B 1 [lf 0 1 2 3, .quad (lf 3 4 99 99) N N N, N, N] [1, 2, 3, 4] := by decide +kernel
-- 3 overlap (<= for =), 4 first word, 5 last word: absent words without a read (a note cannot be spent)
example : let z := [lf 0 10 20 30, lf 35 40 99 99, N, N]; wins 3 B 0 z [10, 20, 30, 40] ∧ !gap z 32 := by decide +kernel
example : let z := [lf 5 10 20 99, N, N, N]; wins 4 B 0 z [10, 20] ∧ !gap z 3 := by decide +kernel
example : let z := [lf 0 1 2 3, lf 3 4 5 6, lf 6 7 8 9, lf 9 10 11 12]; wins 5 B 0 z (List.range' 1 12) ∧ !gap z 13 := by decide +kernel
-- 7 count: an added word (burn); 8 reads: a word left out (spend twice)
example : let z := [lf 0 10 15 20, lf 20 99 99 99, N, N]; wins 7 B 0 z [10, 20] ∧ !gap z 15 := by decide +kernel
example : let z := [lf 0 10 25 99, N, N, N]; wins 8 B 0 z [10, 20] ∧ gap z 20 := by decide +kernel
-- 10 depth bound, counts mod 16: burn by 16 added words, rising strictly or by one reused leaf
example : let z := trueCalls (List.range' 10 17); wins 10 16 1 z [10] ∧ !gap z 15 := by decide +kernel
example : let e := lf 15 15 15 15; let z := [.quad (lf 0 10 15 15) e e e, .quad e (lf 15 15 15 99) N N, N, N]; wins 10 16 1 z [10] ∧ !gap z 15 := by decide +kernel
-- the true files pass, sizes 0 to 50 (two depths)
example : (List.range 51).all fun k => let F := (List.range' 1 k).reverse; pass no B (depQuad (F.map n)) (trueCalls F) F := by decide +kernel

def P : Par := { lgE := 1, L := 0 }
def cm (i : Nat) : Term := o.H DomainTagNumber.cm [n i]
def body (x : U) (ps : List (Term × Term)) (c : Nat) : Body Term := { n := .ofNat ps.length, As := [.adv c], vbal := 0, branch := 0, till := 0, coin := 0, lane := n 0, memo := [], x, pairs := ps, fee := 1, cmF := cm c }
def bA := body 0 [(cm 1, n 50), (n 51, n 52)] 2
def bB := body 1 [(n 7, n 60), (n 3, n 61), (n 9, n 62), (n 1, n 63), (n 5, n 64)] 3
def bC := body 0 [(cm 4, n 8)] 5
def bD := body 1 [] 6
def bs : List (List (Mem Term)) := [[.mints [[n 10]], .stamp [bA]], [], [.mints [], .stamp [bB, bC], .stamp [bD]], [.mints [[n 11], [n 12], [n 13]]], [.mints [[n 14]]]]
def ep := (bs.drop 2).take 2
def S : List Term := [9, 8, 7, 5, 3, 1].map n
def z := trueCalls [9, 8, 7, 5, 3, 1]
def pT := pathOf o DomainTagNumber.nd 2 [rtB o P 2 1 (bs.take 2), rtB o P 2 1 ep, rtB o P 2 1 (bs.drop 4)] 1
def D := nodeCalls o P 2 3 bs ++ nodeCalls o P 2 1 ep ++ climbCalls o DomainTagNumber.nd (rtB o P 2 1 ep) pT ++ z.flatMap (·.calls o) ++ S.flatMap fun g => rdCalls (rds z g)
theorem nc (D) : NC o.H (zero o) D := ⟨fun a _ b _ e => by
  have inj : ∀ x y : List Term, Term.ofList x = Term.ofList y → x = y := fun x => by
    induction x with
    | nil => intro y h; cases y; rfl; cases h
    | cons a r ih => intro y h; cases y; cases h; injection h with p q; rw [p, ih _ q]
  injection e with p q; exact Prod.ext p (inj _ _ q), fun _ _ e => by cases e⟩
theorem ni : ∀ e a e' a', (val o).n2 e a = (val o).n2 e' a' → e = e' := fun e a e' a' h => by
  simp only [Alg.n2, val, symOps, limbs, Term.num.injEq, Int.natCast_inj] at h
  have := e.toNat_lt; have := e'.toNat_lt; exact UInt64.toNat_inj.1 (by omega)
theorem sb {a b : List (Call Term)} (h : a.all (b.contains ·) = true) : a ⊆ b := fun x m => by simpa using List.all_eq_true.1 h x m
theorem wf : ∀ b ∈ ep, Wf o 2 b := by unfold Wf; decide +kernel
/-- all premises of recordB_sound hold on a chain with mints, an empty block, a late form and a body with no action -/
theorem inst : z.map (·.word o) = topQuad o (sortW o S) :=
  recordB_sound (P := P) (D := D) (f := 1) (dB := 2) (dE := 2) (bs := bs) (p := pT) (M := B) (l := 0) (rs := rds z) od (nc _) ni (sb (by decide +kernel)) (sb (by decide +kernel)) wf rfl rfl
    (sb (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (covB_live (P := P) (by decide) (sb (by decide +kernel)) wf (by simp [ep, bs])) (sb (by decide +kernel)) (fun g m => sb (by revert g; decide +kernel)) (by decide +kernel)
example : filedB 1 ep = [7, 3, 9, 1, 5, 8].map n := by decide +kernel
-- skip at any place: the same root opens to nothing; no cap on members: the third member is not under the root
example : CovB o D true 1 2 1 (rtB o P 2 1 ep) [] := skip_any_omits (by decide) (sb (by decide +kernel)) fun b m => (wf b m).1
example : blkR o P 1 [.mints [], .stamp [bC], .stamp [bB]] = blkR o P 1 [.mints [], .stamp [bC]] := by decide +kernel
/-- an action's cm, a change and a mint have paths, and pathB_sound applies to each -/
theorem paths : ∀ y ∈ [(4, 2, Mem.stamp [bB, bC]), (6, 2, .stamp [bD]), (12, 3, .mints [[n 11], [n 12], [n 13]])], ∃ p : NP Term, p.okB o 5 (cm y.1) (rtB o P 2 3 bs) = true ∧
    ∃ h b, bs[h]? = some b ∧ cm y.1 ∈ b.flatMap (Mem.leaves o) ∧ ofBits ((p.p3.drop 3).map (·.1)) = h / 2 := by
  intro y m
  obtain ⟨p, k, _⟩ : ∃ p : NP Term, p.okB o (2 + 3) (cm y.1) (rtB o P 2 3 bs) = true ∧ p.p1.length ≤ 1 ∧ p.p2.length ≤ 2 ∧ ofBits ((p.p3.drop 2).map (·.1)) = y.2.1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact pathB_live (y := .stamp [bB, bC]) rfl (by decide) (by decide) (by simp) (by decide +kernel) (by decide) (by decide +kernel)
    · exact pathB_live (y := .stamp [bD]) rfl (by decide) (by decide) (by simp) (by decide +kernel) (by decide) (by decide +kernel)
    · exact pathB_live (y := .mints [[n 11], [n 12], [n 13]]) rfl (by decide) (by decide) (by simp) (by decide +kernel) (by decide) (by decide +kernel)
  exact ⟨p, k, pathB_sound (D := (DomainTagNumber.cm, [n y.1]) :: (nodeCalls o P 2 3 bs ++ p.callsB o (cm y.1))) (nc _) (fun _ h => by simp [h]) (by simp) (fun _ h => by simp [cm] at h ⊢; simp [h]) k⟩
-- tags: with H_pairs = H_proving (and no length test) an inner node is read as a leaf; with H_cm = H_block an inner node passes as a note
def mg (a b : Nat) : Ops Term := { o with H := fun t xs => o.H (if t = a then b else t) xs }
example : let s := (List.range' 1 8).map n; let q := (quads o s).map (o.H DomainTagNumber.wt); Op (mg DomainTagNumber.wc DomainTagNumber.wt) [(DomainTagNumber.wc, q)] DomainTagNumber.wt (LfP (mg DomainTagNumber.wc DomainTagNumber.wt) [(DomainTagNumber.wc, q)]) (side (mg DomainTagNumber.wc DomainTagNumber.wt) s) q ∧ q.length = 2 :=
  ⟨.leaf ⟨_, List.mem_cons_self .., by decide +kernel, by decide +kernel⟩, rfl⟩
example : let o := mg DomainTagNumber.cm DomainTagNumber.wb; let b : List (Mem Term) := [.mints [], .stamp [bB, bC]]; let x := o.H DomainTagNumber.cm [wid o P bB, wid o P bC]
    (⟨2, [], x, x, x, x, x, x, [], [], pathOf o DomainTagNumber.nd 1 (b.map (Mem.word o P)) 1⟩ : NP Term).okB o 1 x (rtB o P 1 0 [b]) ∧ x ∉ b.flatMap (Mem.leaves o) := by decide +kernel
-- the pick by e: the other side of a late form lists its cm, not the filed word
example : Op o D DomainTagNumber.wt (LfP o D) (side o (bC.pairs.map (·.1))) [cm 4] ∧ Body.filed 1 bC = [n 8] := ⟨side_live (sb (by decide +kernel)) (by decide +kernel), rfl⟩
-- an OPEN epoch passes too: without (f + 1)E <= h the later block's words are left out
example : filedB 1 (((bs.take 2 ++ [[]]).drop 2).take 2) = [] ∧ filedB 1 (((bs.take 2 ++ [[], bs.getD 2 []]).drop 2).take 2) ≠ [] := by decide +kernel
/-- the base row maker, with the two gap tests off, reads a member at depth 0 of 2 (passes used) -/
example : let ks := sortW o S; let r := mkRowQuad o 2 0 (n 0) (n 0) 1 1 false none ks 3; let Q : Par := { off := fun c => c == .gapLo || c == .gapHi }
    Q.ok (rowQuad (val o) Q false 2 (linkQuad (val o) (n 0) 1 1 (topQuad o ks)) r) = true ∧ r.b (val o) 0 = true ∧ n 7 ∈ r.q (val o) 0 ∧ r.q (val o) 3 = topQuad o ks := by decide +kernel
-- so rowQuad_Rd applies
example : let ks := sortW o S; let r := mkRowQuad o 2 0 (n 0) (n 0) 1 1 false none ks 3
    ∃ y ∈ r.q (val o) 3, Rd o [(DomainTagNumber.leaf, r.q (val o) 0), (DomainTagNumber.quad, r.q (val o) 1), (DomainTagNumber.quad, r.q (val o) 2)] (n 7) y :=
  rowQuad_Rd (P := { off := fun c => c == .gapLo || c == .gapHi }) (cv := false) (c := linkQuad (val o) (n 0) 1 1 (topQuad o (sortW o S))) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
-- a filed all-ones word (a preimage, assumed away) would let one word be added
example : let z := [lf 0 10 15 99, N, N, N]; top o no B 0 (lf 0 10 15 99) N N N [n 10, I] (rds z) ∧ !gap z 15 := by decide +kernel
-- sizes: 4,096 pairs take 10 steps, 4,608 mints 13, depth 17 stays below 2^64
example : (4096 + 3) / 4 ≤ 2^10 ∧ 4608 ≤ 2^13 ∧ 3 * 4^(17+1) ≤ 2^64 ∧ 3 * 4^(30+1) ≤ 2^64 := by decide
/-- an order with ends, for rec_live -/
def le' (a b : Term) : Bool := a != b && (a == n 0 || b == I || (b != n 0 && a != I && a.slt b))
example : Gap.Ord (symOps le').lt ∧ Ends (symOps le') ∧ zero (symOps le') ≠ one (symOps le') := by
  have zi : n 0 ≠ I := by decide +kernel
  refine ⟨⟨by simp [symOps, le'], fun a b c => ?_, fun a b => ?_⟩, fun x => ?_, zi⟩
  · have := od.tr a b c; have := @od.asy _ _ a b; simp only [symOps, Term.lt, le'] at *; grind
  · have := od.tot a b; simp only [symOps, Term.lt, le'] at *; grind
  · show (x ≠ n 0 → le' (n 0) x = true) ∧ (x ≠ I → le' x I = true); simp only [le']; grind
end LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.inst
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.paths
