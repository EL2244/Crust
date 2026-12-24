import Wallet.CompressingInstances
/-! `once` across a fork: the view that was scanned holds p and never holds q, and the chain that is mined holds both. -/
open TapeTheorems
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.MetInstances
open Par Toy Toy.Tm
/-- The scanned view: p at height 2, and an empty block at height 5, where the other chain has q. -/
def seen : List (En Q) := [en 0 2]
theorem seen_sub {e} (h : e ∈ seen) : e ∈ es := by rw [List.mem_singleton.mp h]; exact .head _
theorem seen_stmt : stmt (chain seen) ms (en 0 2).x.f = stmt (chain es) ms (en 0 2).x.f :=
  (stmt_stable (chain seen) [fm 1 5] ms [] _ (len := 5) (by decide) (by simp [fm]) (by simp)).symm.trans (by simp [chain, seen, es, en])
theorem same_calls {a b : List Q.Cl} (h : a.map hh = b.map hh) : a = b := List.map_injective_iff.mpr (fun _ _ e => hh_inj e) h
theorem seen_vcalls : vcalls (chain seen) ms (en 0 2).x.f = vcalls (chain es) ms (en 0 2).x.f := same_calls (by decide +kernel)
theorem seen_tree : tree (chain seen) ms 5 = tree (chain es) ms 5 := same_calls (by decide +kernel)
theorem seen_root : root (chain es) ms 5 = root (chain seen) ms 5 := by decide +kernel
/-- The two chains differ from the next anchor on. -/
theorem forked : root (chain es) ms 6 ≠ root (chain seen) ms 6 := by decide +kernel
theorem ctx_seen : Ctx 6 seen ms C C1 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    fun e h g l => by obtain rfl := List.mem_singleton.mp h; exact seen_stmt ▸ ctx.rel _ (.head _) g l,
    fun e h => ctx.tie e (seen_sub h), nc, s1, fun e h => ctx.wsub e (seen_sub h),
    fun e h => by obtain rfl := List.mem_singleton.mp h; exact seen_vcalls ▸ ctx.vsub _ (.head _),
    fun e h => ctx.tsub e (seen_sub h), ctx.msub⟩
/-- Every hypothesis of once, with `seen` as the scanned view: it shares the chain's root at 5, has another at 6, and does not hold q. -/
theorem once_fork : OnceHyp 6 6 es seen ms ms C C1 A 1 1 5 scans (Rows A scans seen 5) (rq 1 5) relq (rq 0 2) () kd (7 : ℕ) () true (en 1 5) (en 0 2) ∧
    1 + 1 + Q.Λ ≤ 5 ∧ root (chain es) ms 5 = root (chain seen) ms 5 ∧ root (chain es) ms 6 ≠ root (chain seen) ms 6 ∧
    ∀ e ∈ seen, e.x.f.sd.as ≠ (rq 1 5).as :=
  ⟨⟨ctx, ctx_seen, rows_rows _ _ _ _, seen_tree ▸ tree5, only_q, by rintro _ _ ⟨rfl, rfl⟩; exact ⟨le_rfl, chain es, ms, rfl, seen_root, tree5, tree5⟩,
    okq 0 2 (by decide), (logged _ (.head _)).1, (logged _ (.head _)).2, ⟨rfl, by decide +kernel⟩, ⟨rfl, rfl⟩,
    .near (· = 14) lg guarded nofg (fun e h => nofg e (seen_sub h)) le_rfl, .tail _ (.head _), rfl, .head _, rfl⟩,
    le_rfl, seen_root, forked, List.forall_mem_singleton.mpr apart⟩
end WitnessLedger.MetInstances
#print axioms WitnessLedger.MetInstances.once_fork
#print axioms WitnessLedger.MetInstances.forked
