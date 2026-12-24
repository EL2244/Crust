import PlainWords.KernelParts
import RecursiveGate.RegistryTestEnd
/-! On the test network with one branch, the check that rec_chainP assumes follows from recAll and svOk. The kernel evaluates the rest. -/
set_option maxRecDepth 100000
namespace PlainRecursion
open CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables LedgerRules.ChainCircuits RecursiveGate Kit List
variable {σ τ ρ : Type} (a : Ln3 σ τ ρ) (key : W4) (X : PS W4)
/-- One branch from height 0, with the given registry key. The rest of a is not read. -/
def testRow : Ln3 σ τ ρ := (0, { a.2.1 with c := testCfg, pin := ⟨key.a.toBitVec, key.b.toBitVec, key.c.toBitVec, key.d.toBitVec⟩, cap := 4095 }, a.2.2)
/-- Hash-based signers, and the default memo format over X. -/
def testEx : Ex := ⟨.recSig, 16, false, false, [(vsDf X, true)]⟩
theorem serviceOrder : IndexedVerifierText.firstOk (ServiceTables.text (ServiceTables.SP chid)) 29 = true := by decide +kernel
/-- The record of the block proof's verifier has the header length, rank and id that the registry gives, whatever the files are. -/
theorem record (k : ByteArray) (b : ℕ → ByteArray) : let g := RootCheck.rgy key k (reg b) 65 11; g.n = hn 65 ∧ g.rk + 2 = Shp.rk 65 ∧ g.top = 65 := by
  have r : RootCheck.rowOf (reg b) 65 = sp b 65 := by
    rw [RootCheck.rowOf, reg, find?_toArray, find?_map, show ids.find? ((fun s => decide (s.id = 65)) ∘ sp b) = ids.find? (· = 65) from rfl, show ids.find? (· = 65) = some 65 by decide]; rfl
  have d (n) : dimB (reg b) n = ids.foldl (fun m i => if i < 2 ^ n then max m (Shp.shape i)[0]! else m) 0 := by rw [dimB, reg, foldl_toArray', foldl_map]; rfl; simp
  simp only [RootCheck.rgy, RootCheck.hw, r, d, sp, and_true]; decide +kernel
/-- The table of branches passes its check, for every registry key. -/
theorem table {g : LedgerRules.RecursiveRows.Rgy} (n : 16 < g.n) : rowsX (testRow a key) [] (fun _ => g) (fun _ => testEx X) (ps1 X) 8 1024 {} = true := by
  simp only [rowsX, Cfg.tabX, isC, exOk, tableOf, Table.ok, Table.live, Table.dev, Table.tab, LedgerRules.ChainCircuits.tabOk, Rw.br, Branch.ok, Branch.row, Branch.base, toBranch, testRow, testEx, vsDf, ps1, DefaultFormat.all, n,
    map_cons, map_nil, all_cons, all_nil, flatMap_cons, flatMap_nil, append_nil, nodup_singleton, pairwise_singleton, isEmpty_cons, Sum.isLeft, forall_mem_singleton, countP_nil, getD_cons_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, reduceCtorEq, if_false, if_true, and_true, true_and]
  dsimp only [Vs.s, PS.wide, psB]
  and_intros <;> decide +kernel
/-- So the check of rec_chainP comes to the two checks of the circuit files. -/
theorem mixAll_test {z ct sv ad} (r : recAll testCfg z ct ad key = true) (s : svOk testCfg z sv = true) :
    mixAll (testRow a key) [] (fun _ => none) (fun _ => RootCheck.rgy key z.k (reg z.b) 65 11) (fun _ => testEx X) (ps1 X) 8 1024 {} (fun _ => shpBuilt) (fun _ => z) (fun _ => ct) (fun _ => sv) (fun _ => ad) = true := by
  have ⟨n, k, t⟩ := record key z.k z.b
  have u := table a key X (g := RootCheck.rgy key z.k (reg z.b) 65 11) (n ▸ by decide)
  have i : isC (fun _ => testEx X) (testRow a key) = true := rfl
  simp only [recAll, Bool.and_eq_true] at r; obtain ⟨⟨⟨w, f⟩, o⟩, q, h⟩ := r
  have p := q; simp only [RootCheck.rootB, Bool.and_eq_true] at p; have p := p.1.1.1; rw [k] at p
  simp only [mixAll, mixS, mixK, mixX, u, i, map_cons, map_nil, all_cons, all_nil, Task.spawn, Task.get, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨w, by rw [n, k, t]⟩, s⟩, ⟨⟨f, o⟩, p⟩, ⟨q, h⟩, serviceOrder, rfl⟩
/-- svOk fixes a hash constant of the test network: it fails on networks 0 and 2, and on another chain of network 1, whatever the files are. -/
theorem svOk_pin [Shp] : cE testCfg 9 = ChildRows.KA0 ∧ ∀ c ∈ [{ testCfg with net := 0 }, { testCfg with net := 2 }, { testCfg with pid := 1 }], ∀ z sv, svOk c z sv = false := by
  have e : ∀ c z sv, cE c 9 ≠ ChildRows.KA0 → svOk c z sv = false := fun c z sv n => Bool.and_eq_false_iff.2 (.inr (decide_eq_false fun o => n o.2.2.1))
  exact ⟨by decide +kernel, fun c m z sv => e c z sv (by revert c; decide +kernel)⟩
#print axioms mixAll_test
#print axioms svOk_pin
end PlainRecursion
