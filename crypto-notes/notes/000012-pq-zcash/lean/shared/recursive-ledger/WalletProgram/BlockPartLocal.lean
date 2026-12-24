import WalletProgram.Instances
import HostLayer.ShellParts
/-! Laws of the block part that need no chain: thin, MAC, what scan finds. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
variable {cf : Conf} {ks : Ks}
theorem hitN_iff {b x} : hitN cf ks b x = true ↔ ∃ y ∈ b.flatten, hitN cf ks [[y]] x = true := by
  cases x with
  | coin => simp [hitN]
  | note a j x => cases h : ks[a]? <;> simp only [hitN, h, Option.any_none, Option.any_some, hitK, flatten_cons, flatten_nil, append_nil, any_cons, any_nil, Bool.or_false] <;> simp only [any_eq_true, Bool.false_eq_true, and_false, exists_false]
theorem hit_strip (y : Body W × Nat × W) (x) : hitN cf ks [[({ y.1 with memo := [] }, y.2)]] x = hitN cf ks [[y]] x := by cases x <;> rfl
theorem kept_of {xs} {b : Blk W} {x y} (m : x ∈ xs) (u : y ∈ b.flatten) (h : hitN cf ks [[y]] x = true) : y.1.pairs.any ((Std.HashSet.ofList (words cf ks xs b)).contains ·.1) = true := by
  cases x with
  | coin => cases h
  | note a j x =>
    obtain ⟨k, e, h⟩ := (Option.any_eq_true ..).1 h
    simp only [hitK, flatten_cons, flatten_nil, append_nil, any_cons, any_nil, Bool.or_false, Bool.and_eq_true, any_eq_true, beq_iff_eq] at h; obtain ⟨-, g, v, w⟩ := h
    refine any_eq_true.2 ⟨g, v, ?_⟩; rw [Std.HashSet.contains_ofList, contains_iff_mem, w]
    exact mem_flatMap.2 ⟨_, m, mem_flatMap.2 ⟨k, Option.mem_toList.2 e, mem_map_of_mem (mem_eraseDups.2 (mem_map_of_mem u))⟩⟩
theorem thin_law (st) (ks : Ks) : Thin (S := (env cf st).sys) ks (thin cf ks) := by
  have less : ∀ xs b x, hit cf ks (thin cf ks xs b) x = true → hit cf ks b x = true := fun xs b x h => by
    cases x with
    | coin a e => exact contains_iff_mem.2 (mem_filter.1 (contains_iff_mem.1 h)).1
    | note i j n =>
      obtain ⟨_, a, c⟩ := (hitN_iff (cf := cf) (ks := ks) (b := (thin cf ks xs b).blk) (x := .note i j n)).1 h
      obtain ⟨y, a', rfl⟩ := mem_map.1 ((mem_append.1 a).resolve_right nofun); exact (hitN_iff (x := .note i j n)).2 ⟨y, (mem_filter.1 a').1, c⟩
  refine ⟨fun _ _ => rfl, fun xs b x m => Bool.eq_iff_iff.2 ⟨less xs b x, fun h => ?_⟩, less⟩
  have m := mem_append.2 m
  cases x with
  | coin a e => exact contains_iff_mem.2 (mem_filter.2 ⟨contains_iff_mem.1 h, contains_iff_mem.2 (mem_filterMap.2 ⟨_, m, rfl⟩)⟩)
  | note i j n =>
    obtain ⟨y, a, c⟩ := (hitN_iff (cf := cf) (ks := ks) (b := b.blk) (x := .note i j n)).1 h
    exact (hitN_iff (x := .note i j n)).2 ⟨_, mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨a, kept_of m a c⟩)), c⟩
/-- thin keeps the txid of whatever spends a note or coin held, and adds none -/
theorem thin_tx {xs b} : (thin cf ks xs b).txs ⊆ b.txs ∧ (thin cf ks xs b).units = b.units ∧ (thin cf ks xs b).anc = b.anc ∧ ∀ t ∈ b.txs,
    (∃ y ∈ b.blk.flatten, y.1.m cf.d.o cf.d.P = t.1 ∧ ∃ x ∈ xs, hitN cf ks [[y]] x = true) ∨ (∃ a e, .coin a e ∈ xs ∧ e.id ∈ t.2.1) → t.1 ∈ txids (thin cf ks xs b) := by
  refine ⟨filter_sublist.subset, rfl, rfl, fun t m h => mem_append_left _ <| mem_map_of_mem (mem_filter.2 ⟨m, Bool.or_eq_true_iff.2 (h.imp ?_ ?_)⟩)⟩
  · exact fun ⟨y, a, e, x, u, c⟩ => contains_iff_mem.2 (mem_map.2 ⟨y, mem_filter.2 ⟨mem_filter.2 ⟨a, kept_of (mem_append_left _ u) a c⟩, any_eq_true.2 ⟨x, mem_append_left _ u, c⟩⟩, e⟩)
  · exact fun ⟨a, e, u, c⟩ => any_eq_true.2 ⟨_, c, contains_iff_mem.2 (mem_filterMap.2 ⟨_, mem_append_left _ u, rfl⟩)⟩
theorem mem_notes {b x} : x ∈ notes cf ks b ↔ ∃ a k j n, x = .note a j n ∧ ks[a]? = some k ∧ n.v ≠ 0 ∧ (j, n) ∈ scanK cf.d.o cf.d.P (some <| k.pk cf.d ·) (rd cf k) b := by
  simp only [notes, mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?, bne_iff_ne]
  exact ⟨fun ⟨a, h, y, ⟨u, z⟩, e⟩ => ⟨_, _, _, _, e.symm, h, z, u⟩, fun ⟨a, k, j, n, e, h, z, u⟩ => ⟨(k, a), h, (j, n), ⟨u, z⟩, e.symm⟩⟩
theorem mem_coins {l x} : x ∈ coins cf ks l ↔ ∃ a k e, x = .coin a e ∧ ks[a]? = some k ∧ e ∈ l ∧ ownC (k.lane cf.d) e = true := by
  unfold coins; split
  · rename_i h; simp [isEmpty_iff.1 h]
  · simp only [mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?]
    exact ⟨fun ⟨a, h, y, ⟨u, z⟩, e⟩ => ⟨_, _, _, e.symm, h, u, z⟩, fun ⟨a, k, e, q, h, u, z⟩ => ⟨(k, a), h, e, ⟨u, z⟩, q.symm⟩⟩
/-- a disk loads only under its tag -/
theorem load_mac {st b k d} (h : load cf (st := st) b k = some d) : b.extract 0 32 = mac k (b.extract 32 b.size) := by
  obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h; obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h; exact (Option.ite_none_right_eq_some.1 h).1
theorem mac_size (k b) : (mac k b).size = 32 := by simp [mac, enc, Cod.put, putW, put64]
/-- what this program wrote loads as written, under any keys that open it, or not at all -/
theorem load_disk {st k k'} {x d : ConsentProgram.Disk (env cf st)} (h : load cf (diskEnc cf (k, x)) k' = some d) : d = x := by
  have m := congrArg ByteArray.size (load_mac h); obtain ⟨y, g, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨_, g, e⟩ := Option.bind_eq_some_iff.1 g
  cases (Option.ite_none_right_eq_some.1 g).2; clear g h; simp only [diskEnc] at m e; split at e <;> rename_i z
  · rw [sealB, ByteArray.extract_append_eq_right (mac_size ..).symm ByteArray.size_append, z] at e; cases e; simp [Function.comp_def]
  · rw [if_neg z, mac_size] at m; cases m
/-- a streaming host's side speaks to the local port only -/
theorem side_local {a k x f ch box m co} : ∀ z ∈ ((env cf true).side a k x f ch box m co).2, z.1 = "" := by
  intro z h; simp only [ite_true] at h; split at h; rotate_left; · cases h
  rcases mem_cons.1 h with rfl | h; rfl
  split at h; cases h; obtain ⟨_, -, rfl⟩ := mem_map.1 h; rfl
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.thin_law
#print axioms WalletNet.PlanLaws.thin_tx
#print axioms WalletNet.PlanLaws.load_disk
