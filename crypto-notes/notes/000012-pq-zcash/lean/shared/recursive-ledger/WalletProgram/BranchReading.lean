import WalletProgram.BlockPartLaw
/-! readS: refuses a body of another branch; reads every block of an accepted chain. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane List
variable {cf : Conf} {X : Xt} {st : Bool} {U : Univ (linkK cf X st).prog}
theorem readS_branch {h x ch B} (r : readS cf h x ch = some B) (l : cf.birth ≤ ch.length) : ∃ y : ByteArray × ByteArray, dec x = some y ∧ let P := (cf.d.sel (cf.d.hi ch.length)).P
    ∃ z ∈ (blkC P).parse y.1.toList, (∀ w ∈ z.1, ∀ t ∈ w.txs, t.branch = P.branch) ∧ ∀ w ∈ FixedLane.wire y.2, w.y = 1 + ch.length := by
  simp only [readS, Option.ite_none_left_eq_some, if_neg (Nat.not_lt.2 l), Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true, all_eq_true, beq_iff_eq, Option.all_eq_true] at r
  obtain ⟨-, y, ⟨a, -⟩, z, ⟨b, c⟩, -⟩ := r; exact ⟨y, a, z, b, c⟩
/-- these tests pass on any bytes that the header binds to an accepted block -/
theorem guard_ok (F : Fit cf X) {b c z y} {m : List (Pack W × Bytes)} (u : U.ch (b :: c)) (hm : z = m.map fun y => wire y.1 y.2) (em : m.map (·.1) = (resK cf X c b).1)
    (d : (FixedLane.wire y).map ({ · with cnt := 0, st := 0 }) = (FixedLane.wire ⟨b.2.2.toArray⟩).map ({ · with cnt := 0, st := 0 })) :
    (z.all (·.txs.all (·.branch == (cf.d.sel (cf.d.hi c.length)).P.branch)) && (FixedLane.wire y).all (·.y == 1 + c.length)) = true := by
  obtain ⟨cs, -, T⟩ := took F u; have T := T _ _ rfl; obtain ⟨w, A⟩ := block_ok (y := (_, _, _)) rfl T.lane; refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · rw [nodeK, map_cons, (addM_kept T.nz).1] at cs; generalize (OnceLinks.state _ (b :: c)).1 = s' at cs; cases cs with | cons cs ap => ?_
    have n := (idx_le (fun _ => F.ok _) cs).1; simp only [length_map, (took F u.2).2.1] at n
    rw [hm]; simp only [all_eq_true, forall_mem_map, wire]; intro y v t q
    have k := ((apply_iff (F.ok _)).1 ap).2.1 t (by rw [← em]; exact mem_flatten.2 ⟨_, mem_map_of_mem v, q⟩); simp only [ChainCircuits.St.cks, forall_mem_cons, n] at k; exact k.2.2.2.1
  · rw [show FixedLane.wire ⟨b.2.2.toArray⟩ = some w by rw [FixedLane.wire, ba_list]; exact A.dec] at d; obtain ⟨v, p, q⟩ := Option.map_eq_some_iff.1 d; rw [p]; exact beq_iff_eq.2 ((congrArg (·.y) q).trans A.ht.2)
theorem readS_takes (F : Fit cf X) {g born b c h x} {ch : List Bk} (u : U.ch (b :: c)) (e : hxK h = b.1) (l : ch.length = c.length)
    (d : dec x = some ((⟨b.2.1.toArray⟩, ⟨b.2.2.toArray⟩) : ByteArray × ByteArray)) : (readS (cf.for g born) h x ch).isSome := by
  obtain ⟨cs, -, T⟩ := took F u; have T := T _ _ rfl; have pl := T.pool; have rt := LedgerRules.Safe.block_root pl; have pb := ((checkBlock_ok ..).1 pl).1
  obtain ⟨z, pz⟩ : ∃ z, (blkC (cf.d.sel (cf.d.hi c.length)).P).parse b.2.1 = some z := by unfold ChainCircuits.checkBytes at pb; split at pb; cases pb; exact ⟨_, ‹_›⟩
  obtain ⟨m, hm, em⟩ := bytes_res pb pz
  rw [readS, l, if_neg (by rw [← T.hd.1, ← e]; exact fun n => n rfl)]; split; rfl
  refine Option.isSome_iff_exists.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, Option.filter_eq_some_iff.2 ⟨d, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 ?_, beq_iff_eq.2 ?_⟩⟩, Option.map_eq_some_iff.2 ⟨z, Option.filter_eq_some_iff.2 ⟨?_, guard_ok F u hm (congrArg (·.1) em) rfl⟩, rfl⟩⟩⟩
  · rw [show (netK (cf.for g born).d).laneW _ = if cf.d.builtLane.isSome then _ else _ from rfl, if_pos F.builtLane, ba_list]; exact T.word.1.trans (by rw [← e]; rfl)
  · rw [ba_list]; exact rt.trans (by rw [← e]; rfl)
  · rw [ba_list]; exact pz
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.readS_branch
#print axioms WalletNet.PlanLaws.readS_takes
