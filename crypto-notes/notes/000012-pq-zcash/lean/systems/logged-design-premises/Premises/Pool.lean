import Premises.Coins
import Premises.Ids
/-! The transparent pool of S6 on the ledger's chain: one model for values, ids and the inputs that the signed data name.
It refines Led and TxidRuns.Run, and gives the condition Tr that the bounds on Sup, Dbl and Dev assume. -/
set_option linter.deprecated false
namespace WitnessLedger.Par
variable {W : Type} {P : Par W} (dec : P.Id → TxidRuns.Id P.K)
/-- A maker at dating height h with txid m; dec parses an id into txid, index and date. -/
def maker (h : ℕ) (m : P.K) (ins : List P.Id) (outs : Coins P) : TxidRuns.Tx P.K := ⟨h, m, ins.map dec, outs.length⟩
def Coins.taken (c : Coins P) (ins : List P.Id) : Coins P := c.filter (·.1 ∈ ins)
def Coins.after (c : Coins P) (ins : List P.Id) (outs : Coins P) : Coins P := outs ++ c.filter (·.1 ∉ ins)
/-- C1 and C6 for one maker, after the makers l, on the unspent coins c. -/
structure Makes (l : List (TxidRuns.Tx P.K)) (c : Coins P) (h : ℕ) (m : P.K) (ins : List P.Id) (outs : Coins P) : Prop where
  distinct : ins.Nodup
  unspent : ∀ i ∈ ins, i ∈ c.map (·.1)
  ids : outs.map (dec ·.1) = (maker dec h m ins outs).made
  new : ∀ i ∈ (maker dec h m ins outs).made, ∀ y ∈ l, y.h = h → i ∉ y.made
/-- The bundles of a block, in order. Each takes the ids that its signed data name, under its own txid, and meets C5. -/
inductive Bundles (h : ℕ) : List (TxidRuns.Tx P.K) → Coins P → List P.Form → List (TxidRuns.Tx P.K) → Coins P → Prop
  | nil (l c) : Bundles h l c [] l c
  | cons {l} {c : Coins P} {f : P.Form} {fs l' c'} (outs : Coins P) : Makes dec l c h (P.tid f.sd) (P.tins f.sd.rest) outs →
      (outs.sum : ℤ) - (c.taken (P.tins f.sd.rest)).sum = f.sd.vbal →
      Bundles h (maker dec h (P.tid f.sd) (P.tins f.sd.rest) outs :: l) (c.after (P.tins f.sd.rest) outs) fs l' c' → Bundles h l c (f :: fs) l' c'
/-- Chains from the empty state (C7). Block t is dated t + 1. Its coinbase has any txid m, takes no id, obeys V11, and its coins cb
enter after the block's bundles. -/
inductive Pool (sub : ℕ → ℕ) : ℕ → List P.Mined → List P.Mint → List (TxidRuns.Tx P.K) → Coins P → Prop
  | zero : Pool sub 0 [] [] [] []
  | block {t ch ms l c} {b : List P.Form} {l'} {c' : Coins P} (n : List (W × P.Hn × ℕ)) (m) (cb : Coins P) (burnt : ℕ) : Pool sub t ch ms l c → Bundles dec (t + 1) l c b l' c' →
      Makes dec l' c' (t + 1) m [] cb → cb.sum + (n.map (·.2.2)).sum + burnt ≤ sub t + (b.map (·.fee)).sum →
      Pool sub (t + 1) (ch ++ block t b) (ms ++ minted t n) (maker dec (t + 1) m [] cb :: l') (c'.after [] cb)
variable {dec}
theorem Bundles.items {h l c b l' c'} (B : Bundles dec h l c b l' c') : Items c b 0 c' := by
  induction B with
  | nil => exact .nil _
  | @cons l c f _ _ _ outs _ v _ ih =>
    refine .bundle ⟨c.taken (P.tins f.sd.rest), outs, c.filter (·.1 ∉ P.tins f.sd.rest), ?_, List.perm_append_comm, v⟩ ih
    simpa [Coins.taken] using (List.filter_append_perm (fun x : P.Id × ℕ => decide (x.1 ∈ P.tins f.sd.rest)) c).symm
theorem Pool.led {sub t ch ms l c} (h : Pool dec sub t ch ms l c) : Led sub t ch ms c := by
  induction h with
  | zero => exact .zero
  | block n _ cb burnt _ B _ v ih => exact .block n cb burnt ih B.items (by simpa [Coins.after] using List.perm_append_comm) v
theorem Makes.run (inj : dec.Injective) {l} {c : Coins P} {h m} {ins : List P.Id} {outs : Coins P} (k : Makes dec l c h m ins outs) (r : TxidRuns.Run l (c.map (dec ·.1))) :
    TxidRuns.Run (maker dec h m ins outs :: l) ((c.after ins outs).map (dec ·.1)) := by
  have := TxidRuns.Run.cons (maker dec h m ins outs) r (k.distinct.map inj) (List.forall_mem_map.mpr fun i hi => by
    obtain ⟨x, a, rfl⟩ := List.mem_map.mp (k.unspent i hi); exact List.mem_map_of_mem (f := (dec ·.1)) a) k.new
  rw [← k.ids, List.filter_map] at this
  rw [Coins.after, List.map_append]
  convert this using 3
  exact List.filter_congr fun x _ => decide_eq_decide.mpr (not_congr (List.mem_map_of_injective inj).symm)
/-- What the makers so far have to do with the bundles fs so far. -/
structure From (dec : P.Id → TxidRuns.Id P.K) (l : List (TxidRuns.Tx P.K)) (fs : List P.Form) : Prop where
  pos : ∀ x ∈ l, 0 < x.h
  src : ∀ x ∈ l, x.ins ≠ [] → ∃ f ∈ fs, x.txid = P.tid f.sd ∧ x.ins = (P.tins f.sd.rest).map dec
  ins : (l.flatMap (·.ins)).Perm ((fs.flatMap fun f => P.tins f.sd.rest).map dec)
  funded : ∀ f ∈ fs, f.sd.vbal < 0 → P.tins f.sd.rest ≠ []
theorem Bundles.step (inj : dec.Injective) {h l} {c : Coins P} {b l'} {c' : Coins P} (B : Bundles dec (h + 1) l c b l' c') {fs} (r : TxidRuns.Run l (c.map (dec ·.1))) (F : From dec l fs) :
    TxidRuns.Run l' (c'.map (dec ·.1)) ∧ From dec l' (fs ++ b) := by
  induction B generalizing fs with
  | nil => exact ⟨r, by simpa using F⟩
  | @cons l c f _ _ _ outs k v _ ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    refine ih (k.run inj r) ⟨List.forall_mem_cons.mpr ⟨h.succ_pos, F.pos⟩, List.forall_mem_cons.mpr ⟨fun _ => ⟨f, by simp, rfl, rfl⟩, fun x m n =>
      (F.src x m n).imp fun _ => And.imp_left (List.mem_append_left _)⟩, ?_,
      List.forall_mem_append.mpr ⟨F.funded, List.forall_mem_singleton.mpr fun n e => ?_⟩⟩
    · simpa [maker] using (F.ins.append_left _).trans List.perm_append_comm
    · rw [e, show c.taken [] = [] by simp [Coins.taken], show Coins.sum ([] : Coins P) = 0 from rfl] at v; omega
theorem Pool.run (inj : dec.Injective) {sub t ch ms l} {c : Coins P} (h : Pool dec sub t ch ms l c) : TxidRuns.Run l (c.map (dec ·.1)) ∧ From dec l (ch.map (·.f)) := by
  induction h with
  | zero => exact ⟨.nil, by simp, by simp, by simp, by simp⟩
  | @block t ch _ _ _ b _ _ _ _ _ _ _ B k _ ih =>
    obtain ⟨r, F⟩ := B.step inj ih.1 ih.2
    have e : (ch ++ Par.block t b).map (·.f) = ch.map (·.f) ++ b := by simp [Par.block, Function.comp_def]
    rw [e]
    exact ⟨k.run inj r, List.forall_mem_cons.mpr ⟨t.succ_pos, F.pos⟩, List.forall_mem_cons.mpr ⟨fun n => absurd rfl n, F.src⟩,
      by simpa [maker] using F.ins, F.funded⟩
/-- **Ids.** Off a collision on 255 bits among the calls that give the bundles' txids, no id is made twice, the ids of unspent coins are exactly those made and not spent, and Tr holds. -/
theorem Pool.tr (inj : dec.Injective) {sub t ch ms l} {c : Coins P} (h : Pool dec sub t ch ms l c) {C1}
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) (calls : ∀ x ∈ ch, [P.txc x.f.sd, .fr x.f.sd.rest] ⊆ C1) :
    (l.flatMap (·.made)).Nodup ∧ (∀ i, i ∈ c.map (dec ·.1) ↔ i ∈ l.flatMap (·.made) ∧ i ∉ l.flatMap (·.ins)) ∧ Tr ch := by
  obtain ⟨r, F⟩ := h.run inj
  obtain ⟨a, b, -, d⟩ := TxidRuns.once r F.pos fun x m y m' n n' e => by
    obtain ⟨f, hf, e1, e2⟩ := F.src x m n
    obtain ⟨g, hg, e3, e4⟩ := F.src y m' n'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    have p := s1 _ (calls u hu (.head _)) _ (calls v hv (.head _)) (congrArg P.fmt (e1.symm.trans (e.trans e3)))
    have q := s1 _ (calls u hu (.tail _ (.head _))) _ (calls v hv (.tail _ (.head _))) (congrArg P.fmt (Call.tx.inj p).2.2.2.2.1)
    rw [e2, e4, Call.fr.inj q]
  refine ⟨a, d, ?_, fun x m => F.funded _ (List.mem_map_of_mem m)⟩
  simpa [List.flatMap_map] using (F.ins.nodup_iff.mp b).of_map
end WitnessLedger.Par
#print axioms WitnessLedger.Par.Pool.led
#print axioms WitnessLedger.Par.Pool.tr
