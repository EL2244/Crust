import PrunedLedger.HostRuns
import PrunedLedger.DeliveryShares
import PrunedLedger.HonestLocality
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {Q : Kem} {R : Press} {Y : WForm} {D : List Call}
theorem eff_eq (C : Clean H D) {P P'} {R : Run Nat} (a : R.calls P H ⊆ D) (b : Y.callsV P' H ⊆ D) (e : R.eff.tx H = Y.eff.tx H) :
    R.eff = Y.eff := Eff.args_inj (Prod.mk.inj (C.1 _ (a (.head _)) _ (b (.head _)) e)).2
theorem Press.Seen.run (o : R.Seen T H) : R.toRun.Ok (T.parOf R.eff) H := by
  obtain ⟨-, -, d, ⟨-, -, -, -, a, b⟩, -⟩ := o
  exact ⟨d, fun _ => b.le, fun n => by simp [Option.isNone_iff_eq_none.1 n] at a, fun _ => b.le⟩
theorem form_sub {ch : WChain} {x} (m : x ∈ forms ch) : x.2.callsV (T.at x.1) H ⊆ calls T H ch := fun _ q =>
  List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ q))⟩)
theorem ran (hT : T.Ok) {ch : WChain} {x ps vs} (C : Clean H D) (a : calls T H ch ⊆ D) (b : R.calls T H ⊆ D) (W : Wd T H ch)
    (m : x ∈ forms ch) (o : R.Seen T H) (e : R.eff.tx H = x.2.eff.tx H)
    (d5 : D5 H Q (R.acct H) (T.rowOf R.eff) R.toRun ps) (v : parOf R.eff ∈ vs) :
    LedgerResults.Ran H Q (R.acct H) (T.row x.1) vs (T.at x.1) 0 x.2 R.toRun ps ∧
      x.2.callsV (T.at x.1) H ++ R.toRun.calls (T.at x.1) H ⊆ D := by
  have b' : R.toRun.calls (T.parOf R.eff) H ⊆ D := fun _ q => b (List.mem_append_right _ q)
  have ef := eff_eq C b' (fun _ q => a (form_sub m q)) e
  obtain ⟨r, q, p⟩ := W.form hT m (by
    rw [← ef, o.2.2.2.1.2.2.1]; exact Nat.mul_ne_zero (hT.parOf o.1).C.ne' (by have := o.2.2.2.2.2.2; omega))
  have w := (hT.n7 p.2.2.2.1).2
  have r := q ▸ r.2
  rw [← ef] at q w
  exact ⟨⟨r, ⟨q ▸ o.run, e⟩, ⟨o.2.2.2.1.1, o.2.2.2.1.2.1⟩, w ▸ d5, v⟩,
    List.append_subset.2 ⟨fun _ q => a (form_sub m q), q ▸ b'⟩⟩
theorem mint_accept (hT : T.Ok) {ch : WChain} {a : Acct} {par w κ id v h k N}
    (c : Clean H (calls T H ch ++ ((a.keys H).full H k N).calls H (epochs T.P ch))) (W : Wd T H ch)
    (hx : (h, mint H κ id v) ∈ forms ch) (m : scanMint H a par w κ id v = some (k, N)) :
    Accept T.P H (a.keys H) ch.pub k N ↔ (a.keys H).full H k N ∉ spent ch := by
  simp only [scanMint, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  obtain ⟨H', i, g⟩ := transfer c
  have f := chain_loc (ag_append.1 g).1; have n := Full.loc (ag_append.1 g).2
  rw [Accept, ← cred_loc hT i (f.wd W).wv n (by rw [epochs_pub]), (f.wd W).credited_iff hT i, n.tri, f.made]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, mem_made.2 ⟨_, hx, List.mem_append_right _ (.head _)⟩, h⟩⟩
end PrunedLedger.M
