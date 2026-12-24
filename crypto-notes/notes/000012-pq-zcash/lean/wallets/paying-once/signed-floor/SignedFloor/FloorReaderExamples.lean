import SignedFloor.FloorKernelInstance
import SignedFloor.FloorReader
/-! The reader's lemmas applied (kernel), and deletions of its test. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
def at' (L : List (List Nat)) (i : Nat) : Nat × List (Bool × Nat) := let bs := L.map (AppendTrees.root (nd kF.o DomainTagNumber.nd) 0 4); (bs.getD i 0, AppendTrees.path (nd kF.o DomainTagNumber.nd) 0 5 bs i)
theorem read_inst : ∃ X, ∃ z ∈ ZF r0, 3 ≤ z.t ∧ X = rt2 kF.o kF.P ((lvs r0.1).take 3) ∧ (∀ i < 16, (r0.2.getD 1 []).getD i 0 = ((lvs r0.1).getD 1 []).getD i 0) ∧
    AppendTrees.climb (nd kF.o DomainTagNumber.nd) 0 (lft kF.o (lft kF.o yF.p)) = X ∧ ∀ u y, z.b.leaves[u]? = some y → ((lvs r0.1).getD 8 [])[0 - 0 + u]? = some y := by
  have G := (show bareOk kF r0.1 = true by decide +kernel); have c : Cx kF.o kF.P DF := ⟨BT.nc (t := tF) (by decide +kernel), kF.num, kF.ok⟩
  have H := cok' G c (fun _ a => mem_append_left _ (mem_append_left _ a)) (subset_append_right ..)
  have fD : flrC kF.o yF ⊆ DF := fun _ a => mem_append_left _ (mem_append_right _ a)
  let X := yF.X (val kF.o); let u := (at' r0.2 1).2; let r := AppendTrees.root (nd kF.o DomainTagNumber.nd) (zero kF.o) kF.P.dI (r0.2.getD 1 [])
  obtain ⟨ts, ⟨u1, u2, u3, u4, u5⟩, z, mz, f, ⟨ez, lay, a, ma, es, q, e⟩, k, hk, v, w⟩ : tst kF.o kF.P X 3 0 (lft kF.o yF.p) = true ∧ ((∀ x ∈ treeC kF.o (zero kF.o) DomainTagNumber.nd kF.P.dI (r0.2.getD 1 []), x ∈ DF) ∧
      (∀ x ∈ climbC kF.o DomainTagNumber.nd r u, x ∈ DF) ∧ u.length = kF.P.dH ∧ AppendTrees.climb (nd kF.o DomainTagNumber.nd) r u = X ∧ AppendTrees.idx u = 1) ∧ ∃ z ∈ (ZF r0).getLast?.toList,
      (∀ k < z.c, kF.P.ok (flr (val kF.o) (z.x kF.o kF.P k) (z.vw k) yF) = true) ∧ (z.t = 8 ∧ (lvs r0.1)[8]? = some (((ZF r0).filter (·.t == 8)).flatMap (·.b.leaves) ++ []) ∧ ∃ a ∈ z.sps kF.o kF.P,
        z.b.pairs[0]? = some a.g ∧ (∀ x ∈ (NS kF).nfC (a.mkk kF.o kF.P) z.b.x, x ∈ DF) ∧ ((lvs r0.1).getD 8 [])[0]? = some ((HS kF).Nf (val kF.o) (a.mkk kF.o kF.P) z.b.x)) ∧
      ∃ k < z.c, (DomainTagNumber.r, [tauF X, (z.vw 0).gr]) ∈ DF ∧ (z.vw k).rho = kF.o.H DomainTagNumber.r [tauF X, (z.vw 0).gr] := by decide +kernel
  obtain ⟨A, eA⟩ := getLast?_eq_some_iff.1 (Option.mem_toList.1 mz); replace mz : z ∈ ZF r0 := by simp [eA]
  have h := (H.body z mz).1; obtain ⟨p, s⟩ := c.bodyO h hk; have cq := (append_subset.1 (cons_subset.1 fD).2).2
  have fl : Flr kF.o kF.P DF 0 z := fun k h => ⟨yF, AppendTrees.path_length .., f k h, fD⟩
  have pl : Floored kF.o kF.P DF z.b.toHd X 3 := ⟨⟨mC_sub h.hd, h.short⟩, k, _, 5, _, 0, _, by rw [← s, WB.A, getD_eq_getElem?_getD, getElem?_eq_getElem hk]; rfl, p.1, fD (.head _), v, w, ts, cq⟩
  obtain ⟨b1, _, b2⟩ := (H.fam c).read_len c mz fl pl rfl; have H' := H.fam c; rw [show mkZ _ _ _ = _ from eA] at H'
  exact ⟨X, z, mz, b1, b2, u5 ▸ (H.fam c).read_blk c b2 u1 u2 u3 u4 (by omega), (H.fam c).read_off c mz fl pl rfl mz fl pl rfl cq (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.le_refl _),
    (H'.place c (ms := []) (eA ▸ lay) (fun _ m => nomatch m) ma es q e).2.2⟩
/-- each row of the test deleted: it passes, the form runs, and read_len's conclusion fails -/
theorem read_dels : [(22, sF [] [], 3, at' r0.2 2), (23, sF [] [], 3, at' (sF [] []).2 0), (24, r0, 1, at' r0.2 0), (25, sF [0] [], 2, at' (sF [0] []).2 1)].all (fun (k, r, h, y, q) =>
    let X := rt2 kF.o kF.P r.2; runs [] r && !tst kF.o kF.P X h y q && tst kF.o { kF.P with off := (· == Ck.slot k) } X h y q &&
      !(h < r.1.ch.length && X == rt2 kF.o kF.P ((lvs r.1).take h))) = true := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.read_inst
#print axioms LedgerRules.Safe.Demo.read_dels
